import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1

/-!
# Proof of `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H1.R1.H1`

Credit: @Goodideax. Builds on reduction `R2` by @Egor-971 (@Genbox, @minimumnz)
and the 512-bit-lane SIMD `reject3` propagation framework from
`proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_121_R2_H1_R1_H1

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

private def rootR_0 : Nat := 0x2001000080000000000000000000000
private def rootB_0 : Nat := 0x2000000000000000000000115ffe000000000000000000000000000
private def rootR_1 : Nat := 0x12001002000000000000000000000000
private def rootB_1 : Nat := 0x2000000000000000000000105ffe000280000000000000000000000
private def rootR_2 : Nat := 0x12001000080000000000000000000000
private def rootB_2 : Nat := 0x2000000000000000000000105ffe000000000000000000000000000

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

private lemma init_r_0 : ∀ x : Fin 218, Bit rootR_0 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 91 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_0 : ∀ x : Fin 218, Bit rootB_0 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 122 ∨ x.val = 128 ∨ x.val = 124 := by
  dsimp only [Bit]; decide +kernel
private lemma init_r_1 : ∀ x : Fin 218, Bit rootR_1 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 97 ∨ x.val = 124 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_1 : ∀ x : Fin 218, Bit rootB_1 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 93 ∨ x.val = 122 ∨ x.val = 128 := by
  dsimp only [Bit]; decide +kernel
private lemma init_r_2 : ∀ x : Fin 218, Bit rootR_2 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 91 ∨ x.val = 124 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_2 : ∀ x : Fin 218, Bit rootB_2 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 122 ∨ x.val = 128 := by
  dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem m0_sub_0 : ClosedState 218 (0x20010000a0008000000000000000000, 0x2000000000000000000040915ffe000000000000000000000000000) :=
  (br 143
   (chk 9 5 3 3 6 20 (p512 [
  0x795691ae4408a15ca8c5c91e4b48f32465992f7a289d6090b55a2dfa344cb49c9695b2ae1e32cb92ae4ecd21e93af68e90f58d275caf47ea4e334b965a760b13,
  0x724c85ccf5214e837a76b930e56851a249d9a4ca1e0a30c41542449174ebf4ad22242a4632cb11607cab9194693992112432b5255ec0569b40956d113b4d4c18,
  0x668cd3f55664c9c3366e20475244ad2755643e471d8882acead103e8a2d122c711ca46b90756193b27a5ccac262e4a093e3aa56c3266fe7e82d3f64a9d0d14f5,
  0x922857e88e93ebd82c643a8912850a4e891649755448b48c87bde3a25ac345c61a7725948a148d2d3250e30cb183690640c94758790f91b34878eaa29eead135,
  0x8752c49f1724faf60b21054aeacd2c61e30e2e19a5693947c3c4d52566a7aab88831224549d4449b426d124c8791fc6d48af47d82c7493a6a7b87528aad11e21,
  0x545d9b290b6889452830f49cadc1503122fd4d8fd2f50521f2935911207054ed0f45891c450555c949189f252359561225897f32cd3f60a8bcb49297a2f4ad55,
  0x7d7b050b18291e546d627e61a249f19a7ec3ca19d941959054e4fd55c9c4f849cf7af8dacd88ab4918b12e4bd8793726f23282ab88cc4214650627baa2557330,
  0xa8c3cc3081d56b2a2ce43f50a3357a1fa9dd164643d571117212b4d68a47bdca0a6a55c3d9a21f7f2
   ]) (by decide +kernel))
   (br 137
    (chk 9 5 2 2 5 17 (p512 [
  0x36d1588549be3acd24e9b8b98e936bd0fa5755b4d5729d30e0b0f07d8888b13a48a25fa10a66a260a2763217a854dc9f8cb93c147ea0b190433788b41c3d728f,
  0x5935162d7c947d30d7264d8368e6e1bd83196f717293458ab2e4495629a8ea64912cd196244d155ab4949325ca74116a650572bd848cb2e4b10ba2e52d2a48a1,
  0xbe0ccadcb42b6ca5cc9cde1f493b2c913f8ab2047b8ab49cbecb2e435ab665b2e6f1560d621bdd96519fdfa08c359fc6f82d7c56e764094b558409862f11cc96,
  0x5caf47b9a296837b2c7f3dd5a5e8ad06e45b2cc32e461bdc23a6f177ec743790a848fe2ac3fa4e4e1752726e1193d730513a5c891b34bd93a6e3dd1719a8eb2c,
  0x9724b485b2cb948ca5aa6adc5d2737865a04b13fbf4568c791881265561569925a91b34470c940bf49199309659415cc949386991965195114d65a26a92d0523,
  0xab32527484831933524664cf44d5a32d1419aa466487596c2496a4635956324559b5496582ba4d0b3dc9d27
    ]) (by decide +kernel))
    (chk 9 5 3 3 5 17 (p512 [
  0x4240cf45cd1d3a4dd5f28261a16476be8f1639bc3cc38fe2be36943871fd2685a7e4f059291d21c5c8ea6490f488f72e53a5690efd18627c7bb0d3a43c1632cb,
  0x1166c842adee344892149d4089f27a66c3e1226a63b34f71725693aab8895f43e471d0b95081bc3d231ef2b0891fca240aa59a43d2b21f3726e7ba5711099889,
  0x48b2455a46878ea64ca414cf715949c839b91f0f48c43c24e7e7d3448a4ea059b1127e4449915ac915666cb64e265ee19a56cdc66a3e1e284889b4994ec2406b,
  0x57a569bc15c1b259364591196a3ebe44447531246ca849317bab4b29ee90af61e2f46b2b53f191024dd77277234b59a42642425ee0a9939eecd82850a149d4ec,
  0x242c244450996a1e55c9c3a8bd5590f94a6c238adc4509878fd1954243d3791c755b2520a424369c817d6984bdc4292b7ba5a2b6c72723a7ec5d1e3f4c308bae,
  0x59163dd474dd370f5e9114dd2931c9b98f2104342481a2e9650c473586940d370f18e40a845144f45cc79f943879094fc8d0a43c96a1e2ca65114d31118e6692,
  0x1e408b13cc44fd123225fa889631d1622ad030f162549a4ca444a0a23272062e587485412caa8c749f93c1422a428ba232d13e4462f232b69b888d8d434dd275,
  0x956c9c4fa421730509f2fc8c96c86124854181bdc27d5fa5888cb4f74264e61c5c9391e3f9114155622222cfe4648cf78b9051ee1791f5b4de1e484f70de3f9,
  0x66c2411d232771124644c259a1fd5b371120636511e3fa259a4851121260c757a2e46b4f831245390c15363a90a22bd55942445090834dc9f82a22bd968b2c45,
  0x10acd30c8ea4648c7d96a4305105
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_1 : ClosedState 218 (0x20010000a0200000000000000000000, 0x2000000000000000000040115ffe000000008000000000000000000) :=
  (br 80
   (chk 6 4 2 2 4 11 (p512 [
  0x2e4a715c91c2495a431d0fe26cde5387f1bca790c1c428de848639bd2393c4c4285e678ff030b146c812449b425a2648816b93535c752053afd
   ]) (by decide +kernel))
   (br 140
    (chk 8 3 2 1 5 14 (p512 [
  0x68f22268137922a50c740d728514a6294b639ee3de4e44d532b1a249d073dd720c168c9e6ebd8ec14a792b485253193e0ad4e44cc5848458f260b1493c1cde9d,
  0x983c9a2339f48b6b86bc6d0327e120d12ba44811224ac7f1be824fb14a5a947eac64e0de3fa3ebd03e906d17eac46390747d7b0b03b1f5a29f428892444dd29b,
  0x9127d7a294ea2043e916b96b8b91945c98e6f1af1f1fc9f42bf4408fd11644dfb1b42529629aec923e8389f41d1f13e81a3e7920e4fa3e6f5c86798b3757d078,
  0x344969f41a265968ea8f8165a2a5244b93eb145c91d93a5a47e364088148af42958a10b4f5ec2423a4fb154a40c67a3e
    ]) (by decide +kernel))
    (chk 9 4 3 2 5 18 (p512 [
  0xe9453044290ed126c8998a27572b890e42d369ecfc8591d529724dcae4e345255046694a68a4643c9c5ca6e4307256344b93363e08c62a7a91c9d2183a7cdf05,
  0x2b47da24e8d1045cdcbaa7c7c95b1d8b0b18210254a2c408fa9b25643936204fd8fa65a226ed11c49bc7e271d2164c9365490e2bb0b6681eb454a132a513ac58,
  0xcad2542d0631593070c52266e2d8bd818bd27d0ad18f89d2649b1723349b33e4a4fd2717acf1164c93a628fe57898cd1a2629754f8fd04669270faa919b2514b,
  0x47d41a7e0e116a094eb926e91c94336763049f7ea0cc912795a763055127d117e8179829294e3fc9cf264b148da4e4d6be46cc5106899b92d91c4c0acb691853,
  0x34a5a7b14258d68d9f5065f18a4f0d69382ea2432a15067f8989d14a3c8fad1494c90d6439162524299506649fc628a7949126393c2757a5282f61695dc52326,
  0xf11b528ae7f06b1c64e9f17213eb924e67902914757a4d98a7909f5c8b9528d12e49f428b164b5e562247d1e45e8bd21506d118a12c6b1a28549cf2294bd2143,
  0x3ec5335fa890cf3deb6294fe49d3e10a5ed6cada7c7f3c85f27c7f2647121422d9e3f90a650be159167714a790aec9275ae0909764f6b0c1939ef4f12249d4ac,
  0x31caec24bd23e4464e83a624fc5062292c7e363f47ea6652c5049e
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_2 : ClosedState 218 (0x400020010000a0000000000000000000000, 0x2000000000000000000000115ffe000000208000000000000000000) :=
  (br 140
   (chk 8 4 2 2 5 16 (p512 [
  0x547c9f5c907479561562aca529c9f47c8fd060a1318fa9f419ea26d720ac58d90514e2950216d1e559fe4e2e4ab1272e531b19834b484174409726945c4e1ebd,
  0x2c8990e58a4b2952c3c0c93fc6dae4a44ee1289b1e0e46e3e42484d25210cf84a36c793812ca48f07d58a6a9ecb61e46d0731c8f16285c3ca09631f45ab48590,
  0x48e128db1c8398f2952c9c30cb965913174ada272926226d22c96293b315131566198b6318a315565c8fa7918ea99569ecb453d355c8b924a85a3d066394d55a,
  0x4a50682c1c81b144f90a9ebf4a2850957635298a2ae620dc9f504186a5cd95654c9f2ad4162cf4b18dc7c1af1b3398e325494a4c76284898aa723683949629fc,
  0xc327ca6c2c818fe1036ba2684ac55367d1c4a606
   ]) (by decide +kernel))
   (br 80
    (chk 7 3 2 2 5 13 (p512 [
  0x912252aad299287f8f87f081c8d2d3f923292adaead0fe2e4c7878911fe5a31c638ff0f07fa4cb6521fcb931e062650f21ea5244879063250f638d72dca55b07,
  0x15414c636d731c8d99619d1b63c4c438fa6b9fc23f0331c2ae3e8991b31d135893f230ab31c63e2d2965c3d0a1dc87aacc7489293fa942450e21c913f841ac49,
  0x2ad1f2e44
    ]) (by decide +kernel))
    (br 143
     (chk 8 4 2 2 4 14 (p512 [
  0xb59a82a6265a270f40e8216d6354d132d695856a44cd659fe4eab14e224a0b1506af84f9868357cbc8892e58658d24cdd060a0ce82a0654a274155862d265b1b,
  0x6c898ad215033c9922e60a324ad58a2c414cb54cb75b87a3c4da724b539609ae066c469eaec3d0325b31be9054e511a2869d11335255761ec532ea64141863a2,
  0x9c4961e09ba49e427b0fa4b258b531ae60858a2cc3506069385bcf28b136c140c3c93e30e06cb08162ceca989babd6e1eb92069683f9312e596838cd3253b4d9,
  0x40d054
     ]) (by decide +kernel))
     (br 85
      (chk 7 3 2 2 4 14 (p512 [
  0x7b1d1713116242ad6597a5c845cfc3fc9cc72b89121d2135d13859293152707f93a2ecba98b93345e88aa98b99092154d679390f2e55f49e7f130ad8db5e8325,
  0x393133c6d2714a428b18de53c3d1b2372733884a9453926873f87f2963fcfc67091539330f65853c3d726b93f061528bd5754b23a918a50be96a724d730f0fe8,
  0x2ba625
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 18 (p512 [
  0xb18e3fc4c8ba425e88f3fa068b13f838cb44e5263b24629fa13707a9995535111968990aa53f4c50a74593e85af57229e313130744e5244c6720ec5409e61f25,
  0x53916b91fcf26485c98a8b3046287f36a6a7915ac994c4e1f3122e6b8cd30c83a064e8185888b56b5e3608754ab462d34cd948ad6383f93f1866696d4ba7a4ec,
  0x4152d0744e524798e65894c1d8a1951341c56b1d1219e45926c71e4668b13355a62ca4a0862c0c5391e4d9268b244c1334f2b92ba589862f55b3057231d61478,
  0xa4e899e90730c81a26c535d932b23640c8f162c783a2611394b5d162830744c8f31e4252433506c72824c941aa82a6927fa7ca431cfa4c91e474b145c4e1ead1,
  0xac745c1e4cb44e7e8b992c596c1c27d13668cf418de8388b1631318f075285742c9f44d075e92730c45a4e3cc1d8a31d270fd5898630e7241d3eb90d74267ea3,
  0xb4fc40d167914f8ea4e14e92bd3361e414c7445094e49f99218f0544e1f29105324fe63c9d8a11690cfc5c8414658ecf47f31d0618a8b1fd273cc3c63b251214,
  0x3b30692909e4835c9961726f8d8c53346f294c9638a5282c531c47c3cfe32434ac224ca56383490241992a751ea63f9471fd1f0f2bed745cf45e94a2958e20a8,
  0x3a9a88b91cfc5858f270de529821fa529e48333961305170f0bd18e99a098249d2925254e6a31c8f4a5322454b0f21ec93290f24ea531d12182489170f4db141,
  0xc735c4e6
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_3 : ClosedState 218 (0x20010000a0000000000000000000000, 0x2000000000000000000040115ffe000000208000000000000000000) :=
  (br 150
   (br 140
    (chk 9 4 2 2 4 19 (p512 [
  0xb4c28317a30a0450a744890e294c262aadee2565596d8e192f7035294b6659fc2454aaaa04c123a8797a9d15a35cc55e94b8e8d12449d52aac4956289b1e4f09,
  0x4c4fa3a689af175e8c32f47ba2610650a069eb5c7453e4e6390e5c45d9e9ef290c34758b4da4bf47e88f4f55a628a523aab20458aa69ea264fae845922c9058a,
  0x3258a68a444ea1e1224eab681629a2c335e2e23a89a22c514aad0f78ea8444e4e7b8a78faac245eec914a569a2b10a152986c79593b1ef1d27c9b93949e267bd,
  0x244ae8592b49c7ba275f43e3aab18a3143289eb7a4f4f494c363858d3c2b50e5881974b44ee2812c4a152c74568f729ca6b154a53cfb2709d7ba1e56821d4a83,
  0xcc70f721d869da273922e63a572741b149d15a43c52a04c718e54ab45286156a3d064ec747ba162272741a1e09f5345e7abd04e93149ecaa526d8a6b8ad1ee9b,
  0x4dcc718ec943c8d8919c92b9384d69e4fbd
    ]) (by decide +kernel))
    (br 80
     (chk 7 3 2 2 4 12 (p512 [
  0xfc9c61244a916264c94939531f10e58b4443b5dfaad12510254bf489c14fa618751954fe0ab147427a2b829631b6b9250fe2c5ae07f48d1f15c9e7a90c160e9d,
  0x9120e6bd2c3f8b130d8e9a8659fa561fc914e433270870ca9165bf4899ae1a2958ae0a31cd184c74216abaca9a31cab8e83
     ]) (by decide +kernel))
     (br 85
      (chk 9 5 3 3 5 18 (p512 [
  0x9da26905e658cb85a8e49d4ba6d4cd784c947b92511385cc5299391318a9ac7672275529e8f718b99324a0a7a6287f2752b658bfd050ba6c9c664fd68aa60b1f,
  0x162ba4ed132c3459a5485765d0417a2665c2cd78885742c66ab2d135c3449d3159a526b25254b05a68459ef1326cd71a26bc164226c9124ebd916a5a270b02f4,
  0x6585b63916d135e1222d1b122244a5639166b8d747636d12833d82cac8ba7e9ca1e54953504bd988a59393f6b87124449e1e44d1f0b1ae336929f92341829651,
  0xd3c8ea4e8f21e334a524849629af3f82c4c113529234f639ae19a4db44d70fecb93852936d12648b35e7e35d112944598e8dc4c64a833d11ef77e888a949b32c,
  0x7271a2a08a5458f722d5387ce468aa5fa1974b336c722cf714e1a541b19170f07f22d8a8f066b446695eca49d0f22ea619ac5a0d3e12524a1d042930f8ea829a,
  0xb3358a1973f18af727ed78e89ca4e66936c54e927136c535d7a26466891d2e9ec729f1b1ae8b49d5a1175294e65bdcd746c52b1c859366890e6b88ba24ad3459,
  0x46c52836a16a52649
      ]) (by decide +kernel))
      (br 132
       (chk 8 3 2 1 4 12 (p512 [
  0x6b258e08382a9479324295a23eaf502242cb26c449ae3898a35cdf054ec94928cb22c2c59a93c1456b258e33422c6f6890f56c4e5244caec9432cd792c153b23,
  0x94c1244bd0a56392b26d1e4f53ac511e45887c9ccd379068989c144587f22ccf1966291737828cea6d130fecb186cec2e1e20c2d91629522133871fcde41c145,
  0x7a8b2829b066d767683161a08b13f8668c2439d8674d9162f4cd49d0713045a3d8a2cb3109147b160e22daec90c547a8a6387b96c8122cc7418c722cde6b841a,
  0x3344f6bb3b18a569
       ]) (by decide +kernel))
       (br 142
        (chk 7 3 2 1 5 12 (p512 [
  0x454921388a9a6845a654d2424ca3ea694e49e566f529fa2374b334a8c9d7a5e44e66e6f1823fa7e31d3fb4c4c3893742ccb93c7c9398e3793a3451fa4cad8b05,
  0x49c62a0c53c25629531319632e6e4ec4
        ]) (by decide +kernel))
        (br 144
         (chk 6 4 2 2 3 10 (p512 [
  0xecd4ec1ae66ab4eac90a56697a9d9ae27cbd9589190ecd4ecd7418f2324336b29d9aea5116265ae9daf44ecd7278c335cde9d11e30e6e8d9634ed4a4eaa64b05,
  0x20
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 18 (p512 [
  0x8f9f4cb26e4e89b14158ce7baf6832b113a592747e533f15b619ae35d45226bd3244f9bc628f697490fe609ae257274f8a55898311b22cdb2b31d4961ce67b05,
  0xf48ca7ab69fc4c61a8248d8c61a8262d658e3347f52cb4b16366bc946691b4f98a85a8a52c9f42d396baf6921072907f93cdc314b1899862c54ac71868d8890,
  0xa958f2b11e3e91342d1f4ad4a7e88b216a546c9d92aa4de44c9b27c40a448907d5893e831166f1128593e43d1b41a94fd2465fca58f91b89b14baaba9ca967b9,
  0x8a54cb1c13a4cb1c52a167f8383458e3d514859fe2620ea693d173f19a8598643cc75058b3507f85a3614ad10c90f18a5ee64c966c7c1e468c6cfe1e51630c61,
  0x24e52748868a44fa66b14859374441fe0e6bca49da17356892923c48ac468c2e7e56c62ce6561fd3ea508f2571b3f91b878cd45af50614a7f22c45986283074e,
  0x7489a8653a3c32cb71f628899869d3358e47d0735c92a3f5b2c2a2c4e7e2f466b166a1a283a2761aed04f20ae2232b4990eb122c892449f13746d526b93f2513,
  0x4c89a2c7f628bd1a2c512504f9627f93cdda2314629a2cd63d7446c652f59a27f3731ca8a94bd1379598e9d92c449fa3f290aea197a13b270cd68c6e4a2268da,
  0x30d9689c7c295ee43962a94188926c9ca2c30dee89aa31f196265296b936ad0dab2cf45244788b89d049cd458a2f5ae58c9592fd08f549ae42d7a23ef719d3b4,
  0x3444dc9d659a2ad1a2bd3cc943a883bdc8762913568756685f15a9ab5e3608b89b16522b58ec914a4f4b11629ec944dc4e4e315272b6b7a4e2c4a53fc947b927,
  0x2b475314bd1179baba22ea6638cb
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 140
    (br 94
     (chk 9 5 3 3 4 15 (p512 [
  0x252c45b449ba624c527689eefd09d2b52298856a44851f5a211d496a6496934b3de0f093c8345569d9fc20e4f348de8b0fe4770a49bf6263449aa9a85c96430f,
  0x187ebdd211370564848c4cf75bca094d8494188c945694d92cf47b8f79ec7411d3fadb6548cb9295a26b88eda523a7c142254f82a427bc7d5727163889368499,
  0x6c1fc8a13a6b53891528d116c6b4842d89168cad3e3047f2063fd043f9371d0fe819369f378829fa5b20a25cac6b1411ae48d960a9894f89c6c1e4b61d8d74b4,
  0x54c8290b14ec94e66ecf10b8284f0a7a49fe964ad119cd3c444fe41883a7a7dae7b9055158a0fecf0ab7bd3e26114693dd0b3f45060b6f0c96b9fb031ef398fc,
  0x892cdccf47c4f9568ec4427d0655c24f22ae433d1075068a1028b5593518b2b48cab325078484d49e2f8ff4f33e2641d4514f44c9b0cf1162aae3af71364f4fd,
  0x1036f4453526e60bf4ab07f2ba1627cb99b8a722c7f8f89b9fccf47d236898b052168fa6e4f93747da227c4b33e1283c84474de4f99e8f
     ]) (by decide +kernel))
     (br 86
      (chk 8 4 3 2 5 13 (p512 [
  0x8aac2c54a2c52231d0e830c73c8b14e9eea17e9251c43fa967b8f727aa5c9e9e314d187aaca7a1e639621e4870d2439629147a0c68a82162a5638b14ea86131d,
  0x8cf452c89e067a81913929ae42d1727cc910b3493e64c954184cd45455d26e7d879ee1a29a8d2ab4dd261d5520d13caa34b3de4e26f4b3dd1310e4d9124454a4,
  0x932c50a949b588b1488a521cf714ab194bf4184a151592294915892568864d34fd3140cb559a4b136a961245c9b2a68bd2d031ae63a06589a2fd1ee6ba1f258,
  0x12709149e2623d4a8315131cf793a06ab079276970f2ba12283284a1a0e3ea9490b269b090874195643cc73dc84a1d9227d4a21d
      ]) (by decide +kernel))
      (br 78
       (chk 8 4 2 2 6 18 (p512 [
  0xf379634ee3e21e931fc8f8fe46d1f95837c0c7f3cb5c3f8b9a7a1f137ea843f813d12775293524a849a41150298c74b0a630b11d41612415133de4a9b629aeab,
  0x8e3f9af0790881881a958afd0fd62c747ec4e1e791721f509296819dca726d9e23a3eb5c81a44fe26c425ae48a067f53cb2a966595d89cae4e16c7744cc741c7,
  0x64f8d3f70b1b95848a165121252b2caea4a67c4c32e4f076391d40c6f409451ee6199e89d2e6a424a72bec32bea58da678659735f33d1f818b98db5c9194130d,
  0x5c8be529744850b63c1c9b94e5757229d9e3688f2e4852e236a259662832cb6618d6d709128b143889f5885b26d22515096598b030a09458a91bdc1ac9b6b81b,
  0x2043888a4f1ac929728b027c9d1f28902c519e6b92b93c4ca291b
       ]) (by decide +kernel))
       (br 142
        (chk 8 3 2 2 4 15 (p512 [
  0x243d026b89b136ab11248a3c20d2269628408f35710a1e48340a9c6887f53a8437a3c9b829e4ad136aac4190a2d9fa4095636942910b1338fa32dfa42cad4b09,
  0x91409759b90343d1e831ee346065e5faab888ccbdc7ba06c72067bcae0a2ad4b2971145c2967f47e0a87a224153d55d8c8ba9ea9858c5d054ae8a9ebde4ea516,
  0x4d93e9182b144dcf7628b1113458f28118a44a445890e89a3d0621e850f740cc742922cb35d4223c1fc8f8ba469bd2d132269ba630f18b1f558879ee2268b1e4,
  0x5cb5c20d966ba2c449224e4c149c5593f4b0c3131568908f24d564da1440cf2914084fa6af744c871d44494f5c936345faab8886392b60879a083fbf51281344,
  0x43ca8b0c63a1e818a910ea1122837b86f6c489c5c93a8b2c
        ]) (by decide +kernel))
        (br 146
         (chk 8 3 2 2 6 13 (p512 [
  0xee9681c467a14a48c14c91138291394a4e6d1fa4d52968aa33dae841a453b174b933268a76a7c469a2445cca4a512249e562e69263c1464c242050664c44fac5,
  0xe87d1fc911b53e2bab91222e56235d3f0527630dae5cca5faa521221c93c15225c8815294941652689051a22950664a44428d25cd0430d4182d441ee9aacf4f4,
  0x1291a847d122848456bb24b90b941a1ea09923e86d34542b1187291ee53d5f2be88cf54da590944d4d85845a72d72ba61a1713664fa35d4f575131f453ca2c32,
  0x2
         ]) (by decide +kernel))
         (br 154
          (chk 5 3 1 1 4 10 0x1b129e28491484a34d4a48493e6d09b8793e56d1ba5a0653e9a3261214ac747d13828c7294bac5 (by decide +kernel))
          (chk 9 4 3 2 5 21 (p512 [
  0x59faae927526be8f86b99e9da3f0320663c9ca48dacc9fb1b58903186f71027f2453ea58285cd949dc1541524c91827b992c529a2072727cc382a0e62a96133d,
  0xa15c8d108447d7230d1e8310f18ecb4eccea8a36a13250ab17e83e9ae5ca841e4a15c92789ac42858658a4458a7c1450348902192912e536175561fc914fb14a,
  0x2849b6491122e81a7293a048f31e9ac319257172314d67b840a0e229f10a12745c9b48b155564d0420d8655a826493e14130ec6458a57ba05961fc8b6bca431c,
  0x10227d4a49d2230c572ac41a0aa527e96c509bc0d278290ed794bf4529365c8b9244a58d24f9a2a5419928186893ef721d03324fa11b41956a51a29b0a541936,
  0xcab186b90b11ee889630f3c8cf186589aea940d0655a945c9a262a3640e62186f72c63e5451f378a55049b30d1e85458a10f2414ca50b0c9f0c327e920750685,
  0x653ac4c33c841ac4c384a3c5153127695c1586284c91926d20d631f1a27b98a2951e58861a84c540a7c89850c14ab7b8c93461e27e069b4283ca6c872068924,
  0x7d5491420a64d3c8dc3d42204b948b0c848d732cc3528812ac899ef0f48d4c43c7f24da2117a6c3c4f5c82fa1ea132502b121e1bcc91625b2ae36192b12adee1,
  0x879ee9b27d222ac3cac48923cc315658986a92226b986589fc8483b204a123d8658a443f89182a1e589ee9f528812ad0f2366389140905afa1f134c464c24554,
  0xa12344c5a68f73ec2c489969f368aed7c3de9f4d47c29e8f9469a94921285293ec2c3f9229f2ea948298e23c82a7c7d26d126483dd1e9b8ae2062b8db2479206,
  0xfb2731c24ae45d23609f36a44b99389f9dd343ca223dd861fd3e1fc67a846f27c261ae831e4a7b0c9ca9e7bc2c3fa7e9620c471e49c9946891684b1c89
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 80
     (br 78
      (chk 8 4 2 1 5 14 (p512 [
  0x9ccf11b3fd3e6e594b191b5c659128787a42c4e4b09206929ae4d922182b9244c314b0fe379525b47d3993cac3f9ee879ae609873f0c326e4e8e9ae3fc860b07,
  0xfa5caa46b99652c932a66a35d1b31cb94e6572789c144f60a316a5c160616cab8da622c41fc899e8659fccf1590b052b6260b13f9732b30c9129c6b0fe81858c,
  0x4a6092547c9b1bc85936379266724a7f29e0627a5b2ac4d9023f87f3f66a90c951f8d87d11d33c1d4fa9194f273fb5cc36583fb1ccf0cb1fe1e31c811fe36850,
  0x3dd1329cc322660956d7226b92
      ]) (by decide +kernel))
      (chk 9 6 3 3 6 18 (p512 [
  0x19620fed13f4b92ad4aa7928ad03a99655a1cf71e54a910d11fd4a6ba9c3f9ee1ee245a325528658cb63cdc819966bc8d5b2b0916387f245032e4a752c1e3b09,
  0x62851563fa95fa838d10aead31c368a57e8fa2175946d2956992911564f4ab18ecb44d4a2945694a791ac40d4b21652acac66e0d6ad648569fab11ee9f91cac6,
  0x198d65891d3448db5d0e10eb1244d7474559d48e90562d1d43a062685294fefd24e42a7a2ae261af4119263cd4910d73f9ee156379aea799c8d9567f898992c6,
  0x2b19b89bb4463a527524ab1a090f162a093f032ae473142889a1c8323e8985f43a14a910e910ab23a7d10e264d922d135d5a0589ee89c74d743906753242460a,
  0xa2056227cab0ca48b44d72dc7c2f88321e3e54cc7237274ada2f71ee1a24d99cc71625c8fe1e31c85aacd737865a46c74dcbf1324a89a366888ec4c5b54c9f1a,
  0x6e4a94c9c32a87078ea4444d0e3b8da44c5b3dcc34883c8d78d9626731c6890e6b8894ac2da9ed7282c0922d182868a7e8bb0d0f27e7a27cd158c9432e164fa7,
  0x3a043697235d273de568fa271b0678e9aeab11d4c868a15073b9131e50ec724a29b1d18e32a3e899f4429b5a249c32ca4c7839fc8781b69a94b44c38593e52c4,
  0x56c243252dc0c3ea0ef704f9346d2d9293
      ]) (by decide +kernel))
     )
     (br 85
      (br 143
       (chk 9 4 2 2 5 17 (p512 [
  0xea449d2143f916891224eaa44da4e44c43923273f8cd32ca97bdfe830508f5490a52868a4b0b24a575e93a14acb35d5a14a5eb44cb2e4659a23dd0bbfd060b21,
  0xb6c535c93df493d144fd4329da26b885bea8b993f422545a890f14b032a5a23dc8538821eb96694ad148d246087f688e2247322949b33468c9d8b298ea2219c5,
  0x3fb356744c5ee82f7938c50cd68c3d371a20fe7e6646119e6a113353452b9ed0458e8a7eaa6371111335d279294f44e92a2866b449ba872553cb99486697a7f0,
  0x206659cc8c66e6e9189b0d126cc5a7a47250cd1e63b3d19a15b594f5a2878796319265d4d237b847b3466a7ad132c3353948d8a89bde821fc6593a32c47b446f,
  0x70f66992326270b0cb7b891668d14d6de316524d55b899514a6a60cd9fd53b18d12dc3c85a2644e1e8b9bc74aaa16244ad1168dc4d3d9b95c688cb9fa564de62,
  0x3461e6090fa8a633545ca9a36ada1e21cd732d3949ca8c6c5293
       ]) (by decide +kernel))
       (br 149
        (chk 8 5 2 2 5 19 (p512 [
  0x335c19a5495d0b689ee8f048b35a26294a7f30ab4a36a6a8a3dc8dd945e99a7bd2e8285d3e4e53c5fd3d68cfc4fe36d710b5e53d42521212a5689af273de3b05,
  0x646b99689d046bca41173f6ba4e6594f32d8f091a28587f1ad0b6391b6bc466e4dd1353cd73de471d29e12252b467e116358bf3f42dae7b890acaa3d050b2971,
  0xc5334a2925516ca699189b32c47a7eb90679fb5e83091726b9a2a28c90cd2e64e4d9af1192c84639ee3dd2246dae3dd365bcf7938a8c9c8db5e224fe12216812,
  0x2b522529fc8991b2829cb44d7af8c744e9e49c44cae6bd7c9c90b93a633f7e93f40d1b9e83358e818cd29e6e64c9e4b1113f6b98a4f54527e81c2ca7d4e6e136,
  0x49ca535c3dd4b46d29a0a9a91a063461640cc737cfc66862d05ee22e2e8f11b9f91e2ba165f0c95695217ad1
        ]) (by decide +kernel))
        (br 146
         (br 136
          (chk 8 4 3 2 4 16 (p512 [
  0x6e7f31e12d144e4f0b05742d8e27ecb28e85b1e4e2b62f2261f5319a57d0b0d240b369e2f85c9967a3dd0e2b53743e4e49d8d0f2aad943ccf55b6894189c74d7,
  0xe95c628a9205a233466c8491898d14d8414bd3290acd31445c4d72334850cb3cab44da744e87f43c8f65d1c66a27510cd65bde4f4129e2bb4f26ccb8798e43c2,
  0x528f221e9ba9491b4992cd1ee98a26ad11229d960cecb44ec25cc9c3366e91a269d20a4898a3a88f26c91569354
          ]) (by decide +kernel))
          (chk 9 4 2 2 6 18 (p512 [
  0x92874898f54d4ecb35e4e2170f7b8a99a26921e54d273aa8a7bd3c46d53879ee8f0bdb28cb64a0b3f89c24a18a1b2cd251e6e6490b17a3a93252b448db5e0b21,
  0x4902d3c4788722c91a5a24459232314b5951da7a165bd37a1b2e1e818a515a9128642d539ba7e29522cb6388714ac710b54e9eb2d343fa622e48f2649db68529,
  0x4882d91e91408996282f26d275eb44b6ac2b48a92967ea0491a494b5fd4f59e4f1335c93a3a46eb6899ae4e88b3dd03b3a9b3fa0c1427ea9d3e3623a59491123,
  0xd1d5ec2d023349b23a63d252923a85c4c4fc5f8db5ce24fc46d0b2e844a9f1d5290b475675ec9ca7c3c4761f494a42fb5c27a5cc3e3a859af134894f43c31d0f,
  0x87f21c9b44863ac6a5548a523a8909fc761ea9a481663aa533652236adcfd3d4a5270a1952a55349b87866a86d1939ee6bd4450d4d2a36d1c86d33485328d744,
  0x64fd0f1728b89a3c64a6e44d1bb39413dd1e57cb7cfd852bf813790b4748ee061e43cf798c9c5495a0ca1e57ad12b522628cb314329d4c94394a7f081a2c7f52,
  0x8c639267730ea7898cb265374a4a5c2c56da265d06630f19652487d4529133318e8d71bcae44c43d264e9aecba0cfc4e8b7b1d039f97c58e1e8b853a170f6891,
  0x11744cd72c6245a24e49ccdc25b2e3a505534
          ]) (by decide +kernel))
         )
         (chk 9 4 3 2 5 21 (p512 [
  0x9a629ae4497341938c791cfc53a3c344ce5487f9384cb14b9948a5cd5391699ac9c8b0f29e379265384494ad11bcfe29c93458cd3f452932c56388b6bc760b13,
  0xc24c51235c9b4c922ad21e569368f08726d8a5c88b4787f9195748c48d045055b5d2369bd3d8e46daf118e852d675968285c9c35c5cce537a094b2970b0a9245,
  0x346c22e4d19a88f57e7a2b4d110a52cf612cd908a519a51523c88a49346531545a08a0cdd233cb446289126487295133115d3461e22cdeb90f787a6c6889b294,
  0x8bd1eeb932c2f58a2f5734f0fe8d9168f8483166a91bdd1b88d067a3dc9a9ee8dd3ca79538790f53d9a5547915cc950434a82cd9ea8b099486bc24f71fcc2972,
  0xe14a43936c52e51f352964e8f746d7a123aecfdfb458485299a5e9a4a9cdc26d8a66b24a9a1e98a2e91bf464923668cd18ec52b8694dea7111ae2b5a257c8f98,
  0xfa3645a3c8d89932cb9a091ba98314b9c29a25b55a4f0cb5749d628ad66973412446290b46d1664a467baf67e5054b3dc30acdb197a1fe972713aae95a5ec8e9,
  0x9a14afd2f866c9e9ec7087294a79389d23c7ea1c91a0857919fc4c5239f8ad53c91ae5ee8b16555d5ba08673debe54cc94de9f1b888ad4c4316825066291cfc3,
  0x116848d14248b9fc6c8b9ae28285af4996885742d7242c8f57c4c91eaf9ef4148caa9ef0f988b1c9c65c8d311a2a9c3e723f4a719c439
         ]) (by decide +kernel))
        )
       )
      )
      (br 145
       (chk 9 4 2 2 5 16 (p512 [
  0x91d84c1cb78d1a0c7c9283d1fdfb1308b3599a334871171347dfa2caa50ce45a66128309b16c8b5ca3644d8f0506e4d8812e60e8f83fc1c5ec7e0a41a7e1e6f,
  0x144393a83b1ca718f2726e3a24ad749d3e1a31d27e3626cb9264899a2909134e9034d91f4cc75162741a25ce64ca2754e9092195c75522e49931c1bb2c6898e9,
  0x132c745a0cc9135348798299290a8329898b127d0544432c9b338ee4596f359e432cb93f51134562a08b91e53f2910a9a9fa81a763f0f01d9fc9b4e94e4c868d,
  0x88c8da1c2134b83ab631c8889fb3f6311b2e9e4382f27c4c93e16c474f21da279196c917240e0e6493a9b9286b01f4d8d66728e45b1c829fa00cd64da7430469,
  0xbb5c9b889fa33458a0613031628495b1b15ac792b2432c1e6eab98e98a3445c93b1d3169f116949823f98e833260a20c68a92b927612504bd29c3f27c7f23663,
  0x1cfd294fab13f8f731c7b8d121d4a53d332544cbe5c5510d7819eeb18f8f729cbd4fa0c13683ab50966a0a22c82c1d8a4dccb7e9053f63e44d091376686697a2,
  0x5e4a49cf783883c94fe17d0762a271d092b3494d1606515ee27419cf75ca6f498ec7c24c9b6b82dae5077b8d1938d78da7c958877b98e4592746cc715c127293,
  0x17ca705f5c98a2e64a31e269d0fecd0d792853c1d133459e264cb35d132f8cb41cfeb118e6b89fb
       ]) (by decide +kernel))
       (br 55
        (chk 9 3 2 2 4 20 (p512 [
  0x254a32d0754a1e639830545887992fd19a1171113d44c154a539948293e5731cfe33445a22849111164782a9487324a70d7428c12161620ad743c6945a64ce83,
  0xf1af032163a2944f1c4c543a648d92b818cd3f8528fed10e487928cd2949d5caa60a8b1fa56a0a6488721532224c322260a070f334428fd42cc32f4b7a066bd,
  0x344b940a431d236204c52e4409b4ca95c2c95a3e13e8a60a1e35ca2a6e8dc7e069b19a494b96b87f46d0f35e2610b0f83a744291f818c5213034d86d4254a46d,
  0xa1e0a649fc68a22609fa13cfe30ca54760626cd71b48d91ebd152cd040d5ad74c91b32d52112d744d36fd09932d5a43d8b096486b9ac449fd1f0ea4497240c89,
  0x8c4cd6c506d1f53a42862a0e9d204e29f09d424d75049f104c309d46e1e7d35852b461665a248392743d3aa91960ecca4e89594b43e4a8da74d6a706b29d1b52,
  0x910e274629a30323f0f13b13448c123c1536196d12249b14e858338f865c7e0621637054f99c2951f4e862a74d6859962263612b6b8fa7119447ca530cb62943,
  0x4b054784eb148523e47d0a368c1c7c6b3cc3d3e3153913a20e62d04f30f325365b18a2159693a5647cc98d8a52366599985893c2d1b4cc14c9438295724e9927,
  0x44cae0a92751ea54246598a878ea660a33592c720e3151d1ae85828c94144860a93a95323346687d20e9d264f30f20e2b8d141c8e93a87ae5524c8bd48490cad,
  0x8298a9d10242532449835288592ccb4790e10307216204da0870b5486d4e9274ed2b83854a94852e4792763a8f19a13c652270b52a1c21d275149fc4c92c2616,
  0x87304a726c4288595c1483c3c4949f
        ]) (by decide +kernel))
        (br 130
         (br 143
          (chk 8 4 2 2 5 16 (p512 [
  0x4448f74fd364e9922f41b8a265912fd18a66996c90c96ba0e0629c9917ac920c2223e9e57244bf40994e29cb11f5fad142a2c7b891445fa41ccb92907649a2a9,
  0x9449d8afd4c96c1f4c35293e29c8f32c9f224fe132cb41dee0fac52e4479ee33962a70c1629726ba7c40d8a991324f8fe897ea0c6294e3f93618a99858fd58b2,
  0x3cb585f27c2619642a9d6b7e95b42c1f216d1314274b187b2cff370408e27eb14fe428fd0fac541d4f4d8c51dc07dee9b2952210a811751e19ad11c53e136c52,
  0xfed131429cce3f8b427ca73386b3fbf49493a2742b3f832d3a4f91e7f05a2949f7e99d9a1acad99cc1428cb0c3659fc9b81c
          ]) (by decide +kernel))
          (br 65
           (chk 8 4 2 2 5 18 (p512 [
  0x1c945899252c1c45a4b134788b2949108b3dd9a4894b2b14a42926488fb1306d668721b54b253faa41fcc1938344d72159a5b1627f928334853c8da5b1fe0e9f,
  0xfc87a14cd89a2c265163f8cf1728535c079865b21647a527f5283f91e93b459b0729634626294fd132a8b2c6683ea8a7f13ad88749e0631c8b21e6587bb2c718,
  0x9e424d105f6291e9963c4c0cad1489ae1866542512244c50ec6b23d4e0f742e561f46592b35267f0966798e4c89dc0cd71aefd11c8d9036898aa711e99928529,
  0x4858e29e8f8d852a3a66d3c8787842a9499132c765818b2743d329133433a94589224c88f52a141e54acb81833e7f036bc946b98a09c68d6c3b15b3045e6b879,
  0x2db347b97c638f742d229933ca716233a942e616
           ]) (by decide +kernel))
           (br 60
            (br 79
             (chk 6 4 2 2 5 12 (p512 [
  0x42369096dee0fb273dcfed12b62d85b1a23e86744c3d961c44f6b84eb5d0f1c42f224d1204fe10fa497b5b1fdef2518219a9b10d0b14f4b7b84e90325344ff07,
  0x1fc49ae
             ]) (by decide +kernel))
             (br 144
              (chk 6 3 2 2 4 10 0x93a6ecf17c575496197aa094f07172329122e60e4d87f6b8b907f3ec1c89186cb528a0a16d75ec9442932848fad1 (by decide +kernel))
              (chk 9 5 3 3 6 18 (p512 [
  0x343d5144e94e49d2dee16c9b4ee1e8f0fa5894e4399a22c7d529fe0e4dcad9830f26e1266b3061e27636c718a6b89d35aba859fc46c9e2e4c12161e47a2e271d,
  0x657a4f50b2ef09132c733e562c49905d678beb91a260a2440d6f15c939f838a74a7174a53fc95ae0935c93af73026893752529b89829dc3c53e7a539a2cf13a3,
  0x3f1171b08d93e9e2e887ac481c45972531449d8e67a921965cd261f133e89bcfd2b21e43d9b2505b7b9273361eb92928798292a160f2916248887a44c72258a2,
  0x1ae5b3f99f2795813e4e535750f9fa741fca743e4e49c8535e4abda0c1c4e89d0bed7928c329c8b89925275131754a20460ab649cff1362820ae492b1485389,
  0x29d0cb35c814e9125e962a71aea53fc94688f731e8aaa82c6969ebdd0f1aec39289d9589fcf463a1e2c4c39fa7a6bc96a229ef717b3d4ed2ba487d256a724e9b,
  0x8e5891f0fadc4e7e2649b15c9d6b885a4435a9c5ca36afa4e9ba6c95a4e49d1ecb44c81b5cbe3dc5b50d0f102488670b649b5ca8a1288822513e8c538865c3d1,
  0xdd4e81903458853147e97a991029b688c719aa5abb5b22e261872729c852c4cd0da3a90a9b0cd588512c53a4cb2cadc4d1e33448a650f1625c9029b21e478c09,
  0xd78d93717c9b149344cba5b1c629a224c3e7f29eaf91e8b89842b34992f43459e2f9ae1885f658a71171347ae407f8d98c75a08a561a26232b05e938992c5264,
  0x31d873526e30cd126e1e26420ae50f304438d647b158e14ed11417e982c53fc9c818a752cb127ad78485be6f272e4cd163095242957233d365394130d16344fe,
  0xc722ca4a8acd27e2c5a28519e9f8b94299a
              ]) (by decide +kernel))
             )
            )
            (chk 6 3 1 1 4 11 (p512 [
  0x137137070ca40a0ebd4f4aa9fa5e9021379ca6ca78da52839f4cb1ee89a3644d163fb14439ae1791e22cd741d361f54e89
            ]) (by decide +kernel))
           )
          )
         )
         (br 135
          (br 137
           (chk 8 5 3 3 5 14 (p512 [
  0x991ecd19a3ea4aad2f4d22048f31d926089119c8515a5290b1b3dd4b4193517a0eebd3c9a4c117a569713050a834587ba947523cbd13a68c6c3163683204ff09,
  0x3247c6c6b6384c99a5287654c6cce314b9294911f4c145a0c3e8bd539024994a4e84917a2491ec5419fc4d63625a9649c6895b354f5214947a31c9ea4a4f23c4,
  0x4dc92a76c515392a4e4d4688c35066a18f4b4ee6227b885ccc4c70abb1663414eeb614e5ed2d8224c6897b5d27ac1459e42e6b21d9261
           ]) (by decide +kernel))
           (chk 9 4 3 2 5 16 (p512 [
  0x3c9da0cc96197b56c859629a90b2c535489e447b264a13e589e54e5ec619e4c947516cb0c34c912568b9205362f53548881674b93053e5bc511f47f47b45fb1f,
  0x3a42a4e6693d336770704ec94752959acb3c87bb1445ab4cd6488340c5c94e3dc871ef3f2f5064f5934f0b6325364ed1685d749491d3ca165e993250f26489f2,
  0x479027f2764d8bd4098ec912224ac75699a2e4814944fb357a8384c1c9b852a6acb668f7334a7a763de633f6293746c8b18a8f5697a13e42a6acd2644dd1ead2,
  0xa3c4ca755a5040dd3749c9ececb623aa7af725459e429f4b4ecf2a3a0d7a4958a29541264494a747a524a4c74853a69155629a37126e4de1c9d91d9097a24c8b,
  0xa22e6e5698f110ff098eb2c3dc8f2e4ca1f45ce25513c89b1253e89d389e4d10a55493e83668992448b1224593d61d3f5448b9b925949941e4b64d99226c8b42,
  0x2eb29aa949aa82810ca4890b30d8a3e8ff2907a3f93542d8a66c244993a52ad268c443287519622848913353aad213213c8a9102c52b5922c47f49cc314a66af,
  0xfa5ea2d111ad4e474c317b114c8f72227eae46b09166a053e5049115b11425367927a3dd3118e9ad3d9a56a4e0a0ac6b6c3a174f49dfa217871fe1240c7f2744,
  0x1ac66843b355af703f9ae973f0fe81a2c56c7f1b8964890343a4e61bf442c91c38b13fc24668bd488911
           ]) (by decide +kernel))
          )
          (chk 8 5 2 2 3 16 (p512 [
  0xe9ae8999662c9e22334ad19a5698b1b14e58a3645a3c66b1c1f59a7ea0613250b097a6532d07568cb17a66c9d0331e4a162cd20e22cc723c8e899ee65ab61321,
  0xa49b23ec52f5221369121485a26ad226cb0fec5236638cb478ff17a08c529c9b1ae3153653a049a88940d06a22b56220e9597b3f32c52e7f2919ac707d668cd5,
  0x56c266b3127e2b4fe2b5299888b33c22c8146dee4264ec511e29cad57deecb8989a9375058b1b32c57dee8d95f61962fd8f94b18a315ee63c260f3d0894d9524,
  0x4d6aaa4c6c8494b47dfb2911349b2d0728a8d95b237458889fcae723dc7bab5299a88b11ef70c3245ee2e8f29b90e94bf63e83b14af82b4da5eb14cd14f44ccb,
  0x19a9ac4447d1388a1251511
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
private theorem m0_sub_4 : ClosedState 218 (0x20010000800a0000000000000000000, 0x2000000000000000001000115ffe000020000000000000000000000) :=
  (br 146
   (chk 9 4 3 2 5 20 (p512 [
  0x646d4a27a8b237239b9051332ee0a359623456aa5163159385096ab12f5058394558d1d10637a24a5212214b552b4448d3381c1dee50d27162d13dcbd4d61f19,
  0x5c891633126aa512258c0d422071f2362446d1e4a520cb70f1ee8fa8646fd256968d62b4c5282bea8a8dcf4b15a866ae466ca4a9a7e8fc1cc52f61f152562be4,
  0x520b872522e4a634c8e6a2e42eeb623ca656d070525ab55e8831724996a41c1c4dd129194f0547e070f1ae61d03448418f2812c54a23e49b2cd11a377879873,
  0x26e5cc8e5648835891a0e91289026d11283c7448d0724d8a68ad47d06ba16565da960aa114e38972a081d48582aa76d08aa7529052951119a52906531a5123dd,
  0x499c1e5216a44a463c8f456ca79194ad7246c58d9072949fab6338911cca66f5c907204b926e15dae67cf781a2c49da26ba0e732e66ba36af41c14584854b4f7,
  0xe81a7e4fcd719703d887142e72314d114a939cd0706d6b91252a0e6590279112529168391f22c93a3f034091f29507399be6e35c16a8fc0dae7bc8c8f9ee3ca9,
  0xd1314589a32d1ee58c8c83a4e9694a3468a314ae97b07294d14789ad84d12565392b39c8e53111e
   ]) (by decide +kernel))
   (br 140
    (chk 9 5 3 3 6 23 (p512 [
  0xd4a46c7f9030991a62d17bcd45a8ff43e6a504914d4f224d1b022cb5aba9f352f6462bd06ff1965c98a1e46b3389a8cd5f1f28a8dc9d078287d284ad2d56315,
  0x3747cda18a3894e5ca346f278f3030d73fc5da7247c29271b23656dfe40c6b8faf42ee369cabc57a46abcce0a2d453c24a11237fc14a2a0c43dfe9e9863fd092,
  0x2a2a4b450331636235732318246c8b6898a5ca0d7a3fcf715e33c9c278793dd1a4288152c0c379062bc8b20daebd448b983c148da1e09c5f848f2035ccbab8cf,
  0x44696a4993d8a2959633c0c26e6ba76ff47e067b9a32b0736091622d4a183aea72f795a06b991846922388de3fd37aea56d107d37a9448a2247e6e10ab5315fe,
  0xe2ba730ee852d5a217cd195c9c3e8ceb4a363147d959b54a2847922cb108dcdd271c44dcae8ea6662d7483468794296ac12128e8854897c8da663de4ea50932d,
  0x6e7b8d6ba3149317cd795a0638a35022848d2045ab5c29d226bcacda09e3c9ae8d4281f4a23991eb488b1dd0303344204b981a571b08d149334e52b62bdc629a,
  0x754983bdc5a85aa94c1958aec4452ac45aaf4799e92b12b52b45077bcb45a8ff1c4b9019314e6458831bcc23dd75475333c94324c51114e2d1468831764898a2,
  0x17182d11422254afd16a4cc2fb15a25345aaf6127e9ac418d15a95a304ad848a12b4d17eac4214be6091b475093f4294893f63b2b112bd6282e6468fc
    ]) (by decide +kernel))
    (br 131
     (chk 7 3 2 1 3 11 (p512 [
  0xfa4eb94190526e669ee29515a4ae5538790516182ae52b9196abd23a5c97a628419965cb34a0ac62a26ec55a915176b13dd4247499a828d18ab51ee66c264703,
  0x13782b1441582b90c588a2a314b919662cce0a91a2c2c4cd5a8d7a0cc39be0a91abc3371f126d7c75232957228b2d48e12f718a22d722ed1e3dc8b1ee8f3789
     ]) (by decide +kernel))
     (br 143
      (chk 9 6 4 3 5 24 (p512 [
  0x2628305038d91f5f11b40e9a7fa0c514ff41abed71fe37b2e0a4fd353fc82a567f976cb2f4d716aa098a9cc0e462c44195f8d91e2f68305969532e4bd1ae1f15,
  0xa4bdd57629aeff099b34c54d57681a7e6bcdc336ba87976968fd43d03628714dd43292662ed339aa1e95a06cb1ee5799687a063362220668d654394ae6470518,
  0x449e45055babb341ee9a8cc41609034499ac55c8a1344b940c8190a96a1f5b1163f5679ab0695a06a565845976378f223a2894b492671139b447b8f73f6a2206,
  0xdfe670f2428e28b182378413346f3391641b1481a7ed71062fa9e6b99aaf4484f50ab53f49b9065ab1421419689ae11ad19ba94468f26ba254e1cc296b26f0e6,
  0x2509ae818c540ca12ec674fe363446b87d24688d135dfe5ce572911abf9339b93720c3fe668d629ae3cc44428f71d98a5d9036b9f54a1bc630fa28d9c6b19a4d,
  0x716a2d46fad9414cc8d2d66ec511a629ae49d031aeff12296c6e8256cd743d3794a844758a81a0c2668ea34bd689c58226e6bcd4689aeff40d6d18abd2a24b5a,
  0x230f4dcb140cd721e6b508d119662a530f162ff14262c0e46fd087ca48346cada073726ed76286f1845d97d0f02a89a731bc614751a0994449a30a34f22096b3,
  0xad2f4cd2b62f4d17bb149ab2c53a6ebf91d609353358a56ad418a2959a8d2529bad5a295c8c3c9a260962304c57b8c13593d1
      ]) (by decide +kernel))
      (chk 8 3 2 2 5 16 (p512 [
  0x2962989cc628b16094a3142d4799f9fe53a2c379ce0a1827350c6c305115a88da250b3060aaf14237b36af87346caf96c540fa1224e7eababe4fd5f236bcad0f,
  0x96c241825ad74e32982bdd114de4624e20d0a1ee7f9cc8b6094952c1449e0a88cb4528a539cde3649c3c8de304ad5a93c6698252853c750b82a2c508a2c9c8b8,
  0xee26e31506379ef2722d820f79397c8b5254a30460a623fdef27508315453fe4e9fa53053dc9392722d49829053de5aa55a9052d4b38ff204b9bc8e22e4a2a7e,
  0x27a84c8cb11
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_5 : ClosedState 218 (0x1000002001000080020000000000000000000, 0x2000000000000000000000115ffe000020080000000000000000000) :=
  (br 138
   (chk 8 3 2 2 5 15 (p512 [
  0x2a5251b5d16a710a2ec659ae6d3c86f29c6490f278d68cc1c57b5d7a29299234d716285a264bb2489a3e32e070f28235dfe5c91f588b947c642e54389c8d16ad,
  0x747a2cab5a919040d061e55c4c1c68a55b5d7a32d132f42257a3e8ab24f83a6c654b25092a32839f4892e54a5a83589ed741d7a17b0f10f1ac1c91a52cb276a,
  0x3348d4a5aa842e516369023e8329126b8fa8b5a8379c4ff2ac831164c53d1be0eb95e8cb0ca35a2c0ed966b90735e066d1335caf47f91e7d52c64559160d743d,
  0x8b07fd052332516cb2f41a97a22e1e2f449c3d1e0ce983478799a8b8988194a60a2cbd0bda0a06415870f266ab8fae447a066697a2f5933111f4ad31265
   ]) (by decide +kernel))
   (br 140
    (chk 8 3 2 1 4 13 (p512 [
  0x16ab68a0e182b149dae6d528a51e48f14a32a4acb2e4518de3b88d33d33659724ce0e8b4e9452e4aaa4685494b52947d1a2aa92746d9e52a46d71435cc1d7b05,
  0xc48dd356d5c8973e85f1a22769745ae4a1658b9838cb2b63fe4660b447f86d6ba0e65a2d6a16285b452529d0703099516214c1688b983a3445a1611baaa350b2,
  0x4d34972d12246890656b5ca69921634d33d355684e95acf2245dc1d7a41c5caf42c69aad52c946899232cd729ad15a90229a92b44ad204895ecb412e713068a2,
  0x1233fd
    ]) (by decide +kernel))
    (br 146
     (chk 8 4 3 2 5 14 (p512 [
  0x8ac2c9569272b61e49d7225ad135c689af3f55847b2452943878a39bb446b90735cab96ab4b98493733c67c2c4497341294678fa29616a0b5c2e6caa0c1e0abd,
  0xa30587c0ca68a14b54a534d745992326061a4819174126445b2450c839a32781ab2849170f0c96b95535da24ecb425d0343da2ab88ab45050b2829bb5d6a648c,
  0x2e6830f6688910935cdab516a4b8cd20b37514e68d90533556a596b447b9ae116b5838afc1482d6cd74dd3116b074789729449d4a66b44d78f8d114acd2b656d,
  0xa287d424d2cb08533473888a52749f99e7182992d70e65583a94a8f2131b24e8da1eab5a88f47c8fc6cb928a5592746d096ba3f37099829634111242511b6889,
  0x105105668812c4c94e93bc383ea12b5
     ]) (by decide +kernel))
     (chk 9 5 3 2 5 19 (p512 [
  0x5451514a2d0c7d0b912e55ab34546eaa3ed045a9570b68c152d8f8ad3dc9ec8cb515d5155b2d33448c852955a44923335730912e8f8a0a2ca7a18a749c160ebd,
  0x68673345a86f2ae0a66b4445ab5ae46cab33cff10f33ce68dc249b91d91868cd612b9899354b496cac9699285b5cb99882967ad115543c66aada219ccd6bcd45,
  0x112cd27596b98f8a1a342565399b349d83c147fa4e9b8b2bfc4cdfe399566b50c7ba064b9168f0a525dfe479127d1fe47a647b99f1b8293f5359a25c84bdd559,
  0x83b97ccb1420df5549ce75728ab0a363ecac5892e5855d4d51aff0e6a75288d154958cb1e8b2389f466e165a14d46a175555b44448a6d5499927aad0d1a2b743,
  0x52964e6b9bc2ba512e48fc1a3608bc1a3cff46d4acf688ff1ff4d13aa4b5c669ae16acd10b5056b4d28a2491f3f4494d6788d6088d33450b2c3fd1a9a99a714b,
  0x1ad448c99aea3a65cfaa5112288fa5a94a970c0deeda294a10b965561b6a5af74b99a1eea39569728e4f3f29a7b8d749cf752a7e1e51627ef749c794ba3c26eb,
  0x74819039e97307668cb33412e5dd160e6686d6bab452cc45a9560cd9fa3cab95a62d12065b090f2518b5a4851142932ab232247d11a5b53b51533448576c27d9,
  0x2c60ecd1af1d568cf0de9f95667cada32d08b5a9561273f33c40d5a5194b236892302740cd7568b544a2e0e32445c4c8140c325ae89a0643d0355cf448cab6bc,
  0x87a94939ae83868c4e6e44d5622e1e1170734445a072b91ab42d60e0e23aad4c94589726a95a264fd57372572326b0f6889728668c8d0f5cb346ba264b87d514,
  0x35d131824ba7e938ab9ba4689a1ed10ab688d135c89cfc68b3e46
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_6 : ClosedState 218 (0x2001000080020000000000000000000, 0x2000000000000000001000115ffe000020080000000000000000000) :=
  (br 138
   (br 94
    (chk 9 3 2 2 6 18 (p512 [
  0x9c1e0a29ca9a572741c8b1092be4e22d253895785ae49389e214e248ab42e516608c54c4c120c3e26234ff324378be83a444105117d0747c67418674bae54719,
  0x5a972d4579728faacb19562e4c513ccda9c3e2646cb951c94a6a0e7f907a98ff9a91b2568d88fa3c2c0fa7129c9e35a349ca3e53d05271fe8fa4e20a727eb149,
  0x4c8f9ae669391ac838994e6263fcd735b14144991c626ad6482a8d2c51c4ad19a62aac9796822d728388266c4e1f311ae83a1210b2ac8138b5d9a20d1f41c5ca,
  0xa9e0a0d3615064613f2bea6b1d061e32482c7d1b28a82a46505fa324ab42c9cb8bfc7f8ab116c92797d20c3d8a2e49941ca9a3664a0e61216911c4858e36156c,
  0x262a2cc144888ac2b91f59a116c5358c956c1c25d5b8295a27e8ea82668d656cf5ae49d1d3258b1f10532446a0b11193411ff0762a8c85893c24299fe8b1c4a0,
  0x3b29c208a735cf4ad3347f88b11687a3423a0c37a5d726b8b93fcc54ac50d7
    ]) (by decide +kernel))
    (chk 8 4 2 2 4 18 (p512 [
  0x351d52d246299a4587866c3d9218b0f08513e1eb90cd2b61e8c90e8f3692943ca73145c992cd408c5465412b4b523c3e8bb5696ab10dea321e4096a873351707,
  0xae8cac55a30c21d2e2830541a1e8b1862ba79336c6c529d731f246479430cd2e53f23eb67722e1eafa3214666b24a6a94afa465ca1eb18fc94c3833652289823,
  0x1b6b8c51871919ac9988cd2d48ca623ea2c3fe7a4c59a5ab5e823fc65e7c7135c8c996a09af05176872c43fe4637a8ca099287cc54e32cd7141349b4cd1fe1cd,
  0x1feb121e1e1fec532c659af3d1aeb147c64ac9fe3364664933b38c922d4628ac38c91b9c8c3474ff1633946466a0a439628b65864cccb52328b0c35e6c69fd15,
  0x15f179324892b49f3f15a66cc4033a9ca6dbd5f9daaed72e4baa1245a7acb18a5697243963437f889
    ]) (by decide +kernel))
   )
   (br 129
    (br 131
     (chk 7 3 2 2 3 13 (p512 [
  0xb98a6d2f56a33466ccd4146840ac4f74ba3c91a6e368a52f5023dc7951ccd35cad4e8628915097b3d3344e902c95067e31462a84b9162439ef192925cd051f09,
  0xd13a94b242b63a24aad2d562629270da56ca462a046295a9d2e59a2b4cd43c3c35d3121d96648812763a5e8b5628b5235461e4628fa5ead43ea34c9669bc5686,
  0x24e45cdcb
     ]) (by decide +kernel))
     (br 146
      (chk 8 5 3 3 4 16 (p512 [
  0x1589631625e98b311a24391e444fdb68ca5ea9421e3f232c232cd17ea259a49d1d0d18e98a2964f0514a56a1c2b4da4b94ab10bd444da1e512cd5c93d49e330f,
  0x49398645927504bd475a29782c7c8ea4e0d199a7f2923e688d119d2f2714a57d2e62a7ec382905474ada3c4baad0e26293a3a829b45aa945aa4e98a4648d4ed,
  0xc534485a84c99b91d324a1918c9588d123b232c4c94b8c549cd70bd29da26191d1954256d51524a758a945c963230da6897265935526168ea2449d1d32c6144d,
  0xd76899f94198855a2531659058c94118a22cde55a25317b8b5285316b8b52acd71ee659ae35e170505f2adeeafa6e6bc654a1fab141482b2c58a8265bdd2e8f0,
  0x48c12e57689af273dc84976504fd8d94114d4466ea0943830629b49e50a4e56416866581be0b2b32dee2666d295af3f0ab2f8314e41b
      ]) (by decide +kernel))
      (br 143
       (chk 9 5 3 3 5 19 (p512 [
  0x70871e51a5064e6197c338f20364599d1a2944694b2739ae450d57245831f4613fd1a711465cc74528d1504c33c86d584ab7b84b2046d438814e94745b2d2f05,
  0x9c3c8ae7eb443f5164e85b20dee156d122ca739a94688d129ce6345460a51f9e48f45a2423ad1cd98a08d475a2678ca52acc8d720f260a92a89492143eff1232,
  0x9ad24a2996628bec7557199991d2ec668911f4de879568923a7f8ff534aad166e3054e4711d68a324889f91c8308e2f116cf90e6f44b5cad8ce4593acba088b2,
  0xcab7b91b0d13ea156aa50811868eb5ef28907dae9454f4d18e828bfd1d58c8e321a2a190aff514a186e429373fc9bd351a197375158658cf461a8b3514d7f8c3,
  0xfd758a7e8c32d4bb50a944f4ff8e9861873d3345590b1dcaa26921fe42cb139a451d2a2a38d147687955e44590a19cabb1aa24e88ed74d128ce6061afe546f20,
  0x7ab509133ab2ab68817d8c528faab923271a232d866bd651d50d7652474c33dc9eb14d727a58e3a4289fc753d28446942629b451aeaf32310aa6a3a216fe30cb,
  0x850f52ac44fd43938d148ccb0b1688cb61de4afab29fd767a1ae1973dacb0d0b9a87348c52b2ca70473dee6c314a2ca7e9191d30c910a5474916670a8d0a5c2a,
  0x73669a30f284c914e6494268a1e870c332e531923a539a24d457533a8c7529668d19ec8c4a5353254218ac14e46ba9499a26324b91d1025cb4646a312e0da8d2,
  0x4d468a66cd0
       ]) (by decide +kernel))
       (br 135
        (chk 5 3 2 1 3 12 0x32c52bf4ce99662811aa08bca233b2c932b69b98244a9cb121dfb3d (by decide +kernel))
        (br 71
         (chk 7 5 2 2 3 14 (p512 [
  0x58a2408ff4b90b52d345292f5b82909294d128e4cc8122d8a8eb2c28e9768a6a56cff62d0dee2951d3dc499ee5dbfd0e2d48b16a4596c3fe3a568a27ea5d6319,
  0xc64e23685dcc6f25dee334588adcf54d49e228dc150b13f46cf749d0b82d041c40349e0b1d5a90533456a946f4c482a25af2b15625d1a449024cd0b07993a5c4,
  0x3f415c2f24e0a4ccab9b8792128d94a9fc1482a8450a
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 21 (p512 [
  0xdc476462c4a65b499162c666225460b59bccc2d95ca4a8f2327b5e573f0c518abb4ce0a15c4e9e5ae46d1d3142b7059bb5e567b83396ab2c14a318af79fa626f,
  0x66235411331d46d2625260ebe9391c1426e91ad4a582ac429b0591bdc888a3a34c32c48dc75118281f6ca50c16832726e588b149a662cb41314ab2864efd20a4,
  0xa09b4c19463c9767b9728b44850cdd4315b95bdd2f191a2a99866b8d743ab21dd4628b195887ea2291cf450992a36297a35d592c428e33118ecc4225924742ae,
  0x88d20d8a7d1a25a8bb849faa10ce4396291b5d4a091a098a5c85ca124f14c8b46a3b052c419c7321d4e16dee29d1d58a96863145e9565c98a81040c16129e8fd,
  0xa6d6b8c52daad8619a291a885ca128d9d9092e6829cc14959a29398b1d16a414811e4a36297b350f28eac58230cb14741958582b2c828f729cbb4694641b143b,
  0x54e95a414a35e91d4a43160a0e305c1a368d0852760a519dc82a124ea042360a51af4be0ae8ec1495bdc3dcd24151ac520acb196b13684097a68c142149d2d60,
  0xf63b23088a3a97829fa4150928646b123a1e4ce278a15196209f054493552450ce444d14284ce27c264614e9cc8d3352b5c5958a1fa22b4482b2c1d94681468c,
  0x444aea3aa688ed348329aab4488da34c352848957333dd2f0515b10a7911d46c9e8925e0a7bd045144a499278f284a8a8d829454
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 94
     (br 131
      (chk 8 3 2 2 4 16 (p512 [
  0x2c8d732521e1f48522e5612b829ee8b23ea35ca9c2a92b49e2643dee51c6b3dc92ae4ff84ab42873923ea1ccd7250cad35e1224ea344c2b51d25e7a92c26a719,
  0xbb2b5051191ae44ad8a5ca1ea9889a7ac519ad784cc422d1ea2888cb5273889bd051d0d6898892153a40b258a1bcb2ccd271064ba125255342483298d30f2128,
  0x4e9fe4dcff95c144f66ea2a3a2fc251a19287c450523c0f60a9188d64cdcdec524e1c46f459270df1f42e6629305424cd077999171f44ca4c9e1e424236131d2,
  0x10520a8b26e3fe2687851cb53d93a3e44d3795913a987d48d0f26e
      ]) (by decide +kernel))
      (br 140
       (chk 9 5 3 3 5 21 (p512 [
  0x2a274f37891b155e1bca753c378b957cac57a2dee18c7ed4c52925296928120b1b6784ae4652b148b2d5fe4d4f7117054b482bf50b28220d4a4d4d12fb163ea3,
  0x1f5cc2c849ee35d822e6b74123e68cce6a49c3de864ac8b7f867378959fe93d0d1e214fa4acc122e3ed14bc143293a5c90520b2b256c544c52a46988d154d2b6,
  0x68a26524d18ec8d7235ca0b3c9597262ce48516323e6f2d5a2bb0cfa4abc1a8d65a90662ccc158de629125296af745857a3f1b3dc7be6cab8c535e369c8d17b9,
  0xae91b3dc8ec8ca51762367bd9e4652b145a90ad7a48a3b451329448c6fa296162bdc34582678ae56ccfa0c6e564752b256cf3055e44c23e8d1bd224eb3c42a94,
  0xc999cc6784b5c5a8204b5399eec11f4a593827a347d5d8f72ec6f47c8da76a8c8ccf4888347c84c8ca542945545634253724eb1a6ebb145b3bdc0c7453de4f33,
  0x7c8ca50fd3995e1454348e128d04739a0d721a31b2bcbbc3c5abdd1654cab23a450fd87a4e96cdcafd8c7ea1204b672bd0f9292547686b94bc4c22d378da4a3f,
  0x19230af9294e42aac837e92b8487ea225dc9d0f9891b16abb4246092755a1e379063fd0f5a9cc609ee968ab1a53b84a44879fe46cf73051a41a15a221e35cc45,
  0x36c523623aa1abad19399e9bc243fd253f4972127e8de63b384ba146f4945a91a85c26563fcbca9a34a170914e3aa4afd459351032b26a849168d62bdc3deb69,
  0xff2
       ]) (by decide +kernel))
       (br 137
        (br 86
         (chk 7 3 2 2 5 12 (p512 [
  0xd91c444192e123a1cd4fd469930921235aba45a225d85da1e7b9cc55c6da32d0853990664941424c942d2f2509e17d1a6291f4192d4b848aac831ee96a5e231d,
  0x123689ac5cab31f23d5526eb1855558a8b44b991cc49b92e7b99211af
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 18 (p512 [
  0x6ae6461f467c2d433dd532a63ec3d8215e689723f647271565066e596370f0bec926ea290f4dd8b2d9889d28ca799e87c8c67b04324ab939411a24187cc54f09,
  0xbaa6324ab62972314b97b8fd87855b14b918b0f8d8d12e462973539292b28b2d20a6b28b6746c3995e87ae59e07da29568d28a9bb152526a3dc3b24d6121f434,
  0xff3151f8d8fd444b946eae50460aa7111269698a8fbf45aa4617d8a5ca8cbb9387f8df23504235a3117b8851dc9d2f6bb1828b23eaa935968c549bf61ea710b9,
  0x6291d27247e370527e8e957115c9052831f50c2bca33dcfd9fb144fca582ae4559a24b973319389a9571b0abb18ab20d8a2a3531a5726492725d3afd87c942e4,
  0x54ba22ab0a0c163e52a231b68cb449e8264a4624ed1968a095749e46d14b468b145066a20d8a5c8c52e5170f7ecc49696a47e0a25d563248dc151d44439a36f7,
  0x8c44b58dc748f9ee49ca9d067e146832ad4a2826f21e8b3695d51511504ab919273dcfd58c4464e5da1e9dcdc504714760a277054466ea985151a8ec152e8110,
  0x8a88a0a8b37ae447d799b8469564bc7c6b504937e8f70d1559064e60a890a341956a5628565fa8b504688d122e0b0f5c86898b0f4dc459a23fd8a314b949c146,
  0x1243d055289ba8afd0ff82a34694d646c512e58ca325e0a106fd4164625d4387897294235fa9aa0b230a682c3d1615d0523466a6a4ad2713f93ab687d660b412,
  0x54ce6414fd27e9755c9c9b8afa6ebb93fa0c1493aae3f1b15f4d6a2b289fcde82235fa9cc3c8da4e2bc8b7e90f9e88b9a8a09a255c14689ef1114143dfa82d6d,
  0x14110b8f84ca349720e4655bf4a79053f6461c453d8337
         ]) (by decide +kernel))
        )
        (br 146
         (chk 8 4 2 2 5 12 (p512 [
  0x794b0527f119e91d4145460b1b91b5ca083dcc75b1a5454b89719d5623cab23ace957055a93f26e8591d5da4f0526252a8d8a4dd2349cfd19ea0a7e8ec15af1f,
  0xb1235a906216cd476b62e59d56c9bb34f729909348a5244224a0cfc9e3bc15570f25693a36389565a94a474859090a741474de41b3c47636a5828cf4b446d1d6,
  0x15b23a48ca66f23a8891d50484c9e0a595232831196a5ca2a3611f1146d0b4246993ad425d9a25d4f1ce0aa
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 20 (p512 [
  0x15471d21e889275060a24546c55cc7c919928f92d4b8d73261242439a3e2228da0a121bd1f5051d46e4629509968b956ccfbf61ed1669230fd9192e5cc7d4731,
  0xa26f0544446a8e3a43cd24fd2ba0c8d8a46c9698a23622f7568fd0894695652c14888d2a0c8c0ece64588b7bc3c559112fe23d060a22e1e9727a7e94182845c,
  0x5193724e46a3b0526a3abf4359eeff2692b18c93a823052d8ec14918c6ff2fa5da22947faec5d94a53c9c4ea162ae3a4109fc151a524a755bdc41a8c1f51166e,
  0x95f293373fc1cd2d9b9bc66ad63b05096a67454dd51468de5051d4fd37888889fe8d7ec8c8ea4e8d8968675b668cd7bc3c48a1e035a5620b064f053350f39aac,
  0x4cd2824749cdad418299b3d15623b056898b092b636d709f95f278299a4cc60a7eadd047ba8a888d749d9e59d122048f9f88f1ae9384735cb59fcde822773785,
  0x62aa5f20d2e28c9392f056790b7b847c9ccf8dcb45261234a824b4bcc247bbf67e19f09474fd5194188c8c64867c146295b119f8cd578af1accd9394711252b1,
  0xccfa6f13d50622b287e9824b3363a7ba5c88a3a7f92742d6946d115260a49d11a0ad423a978281fe9350c6f60c14a09094460a9727a66c6e4eab082d3c8f4f4e,
  0x4dd090e645c74678fa449831b27aa09131111d7fa4e5c92739a3683060c9ca0bdeb21
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 75
      (br 142
       (chk 8 5 2 2 6 16 (p512 [
  0xf15919d6266956752873588cc4408bd90e75569050ceab5a92747c958ceab52c949288d294a655982196ad33447c7d4699b0f55dfa2524acd69dc15194465b13,
  0xfa754655afd0cd2b51a2247d28c3fe7a51a3454ef696ac56a504ff2ac9199b2b464ea2ad2d0ff4fd275899b2b2327fa5691a1f1f23ea352c44ab92295a3254cf,
  0x5a5aa4633d464d67b2b3343048b9f94a4a45167f4d22c71668cf0a52d49666ccd570a1d36832726f2d958ff0c64592e33050678f88f89696c14589d51a3e8958,
  0x7d4b458a474332c4fd
       ]) (by decide +kernel))
       (chk 9 5 3 3 7 20 (p512 [
  0x3d6a8288f33cf78c85723d3355c9e222945a9a4a1a6e4c48144c9f5b0b5849fb1904f4c5139faae1e3dd2708b568b15ad0456e8230d412467e45c1482bf63f25,
  0x57050da56830f32a9c9d2b52cb4349564ac95cb56323848b2c8cb549c93c1456bf6260c382a94b53f47b962828857ea3e325042e49ea0cfc65a3c4652d56b3c2,
  0x18c5761c15318f97958c95a77371271c49dcdd1a415111f59a7ea0447d0f82a23290d6b51639fa56ab8987ba1e49cf744e228fad6332d27e678ab33c9f99e1e9,
  0x33ca1cac3a8849b51a234fd428fd0cef703e348f972289bc959f43ea8e0b19066c14a50c1b2ad4b127e15d1f1193909678469622c4d628851b1ab25fd379388b,
  0xe3f5ee8b898792e45c8e6675647d21e2acff4ae2258bf66224f574ac4acff245ee938f7304916198550d621f54349e830594c7cd88f71f55a4894215a3ec450a,
  0x7f2ba0a1eab828cd1499f9874549c5247d82cac93a1e3ea45fa18649c8956656584f71c517057f8fd1fa88972559632ec4f3f2f6879ee3fc917e98c609fa1c9f,
  0x3653130e64d61e267459186d2047955911137b1ab2a2a67570b966866ae4aca7647459375367f410b9294b1a2836a7e60d064e516672b10a6187d46a44958b92,
  0xa3278b3bf50931887c14cd459451facf8892313f2166a3aa34b117b87b36625e4cf1c47ebdd579591124684a7b3f27e50956fd19e37996abc14a9c3e4e49d0f3,
  0x334609569a963054c42aaa1cfc3ea669aa8f2755ccf8293f66c445899a3fc5a99aa6a6e7ecfd5782a232320a5888114c
       ]) (by decide +kernel))
      )
      (br 146
       (chk 8 5 2 2 4 16 (p512 [
  0x8d75352b71b16248a82b90eeab9192954c7e9a4414f25a85d94c891a52247469b6e1ca8a525891d2c5fb5b2da488b6ab2b71119a5685dc145dc473696d067f0f,
  0x6792446babe8f9fa738daacb6aa623b5d1628590b05ad82388ba1a0c40a859e2e43d2ac446b667a1353448b133a55c450915684d26622b4912166a05a9a6ca5,
  0x3ac149385147c45123dcb14748d91193a1273528d71ef1b47c4b63e7391ad46b8a16791e0de429425abdcd716b2710533e7a56a5b1b0854196aa352c642256a1,
  0x299ae6191656cd746cb941a948da52428b13146bc14ad9aefd9b836a3705212ad968d7504b19192311f16a24810fd9bab63a42d0952a848e92d54cae0e693927,
  0x2c51d0f2890de2052324649ca66b9bd32588d7419b441837a3c832b737449294751b91b14448994192285146
       ]) (by decide +kernel))
       (br 140
        (chk 9 5 3 3 5 21 (p512 [
  0xd3f47b90a5aa7b5d888c117667a6289c766b0f0f71825aa366a40962146cf43e3a28d130f744d4b354c489c7411f5d1af3552ad4898b144d6a62cae22475fb2d,
  0x83451fea5849412c62eaa28cf5d9ccb52163646c246837fcac8b7b90b28e668d82855c7c6ba7b0944e3b350b59e98a045ac51acf31485305fa1166285ac75833,
  0x8fa4e99a162674f50c6198c8bb3a57057b91124e5a90a2169295c16361bc1bd1619e8d1be57050de67c74628854ae0a85c7d46a51ee5154a4f5821457148c2f9,
  0xcc12e60acf4585894555e0af795c8c2a68d2ad1d62885304368ea2e41e50aff33d0655c4451c744688d5dac5fa84cc46b9094442356320e0a35b0435a164e22c,
  0x424e9997627a360a588fd316233d111505faad0a3c260ab520a589092d5055d8b551c76ce2667ba34b523a50c0e3dc7bbf51b2b4832d476ff0f78f9bc4cc7eae,
  0x2b507311cf7176770de41cac3ea8c6b8fa30a3e9e46a8b1225d87d7e9421dd5a7546b3c33d7617705a4899a3631462a447d27a34b111a304c58888da084f58bf,
  0xbc4750982bfd1a4f50520a9140b14414939ee8dbfd1a850bb45943ae89399d4395848c149ba5711628a1c150b1f08b3ca561a83238895c9e3a24f1d4147988a1,
  0x93bfc6f23a2291b28cf71be4f2b24e2ed377f8df5d0f724e7b9
        ]) (by decide +kernel))
        (br 152
         (chk 7 3 2 2 5 13 (p512 [
  0x34e51111a668cd88a524de12738d8849dc608b6488e71f87aac8da2656c8d1731f87a5a4dd1b23ea32c542304cd27e7fc6d5647c66aac23572ac8cd55c3e231d,
  0xe91cd4852268f91b91a5a992c5faa11376282e53746e6cc39a96211a9499ab2cd4b184860e6c5c935a094f1108521661cd4b17ea5a629e4a18fc3c316264252,
  0x1352e4a68cdb28fd58c247e83abf6ba95c4488c6c247292966a1
         ]) (by decide +kernel))
         (br 149
          (chk 9 5 2 2 5 20 (p512 [
  0xc8835299e36ab20a3fd054ddfa66a725aa5a234b53349f99e2e45cc242135d38ca51a4a52d58c1415a62a0b797fa3efd535ee47c82a0467cdc84ca47bae54723,
  0x3e6794a11e8fa959b0508f47dfaa18dcb49e88ea16a7a12888ff47d8a3fd6b0544d820cf0544c8311a41ad54a20b4f1278294aff35c88a0a66c7c13cd747d9a9,
  0xcf519052c4938c1294e71b0c133d1a5aa8e3aa1082a26284bf4f939ee8f86694a8489ec9e6f054091f3dc49e3e8ed04458e70920afd0b545c451e11f27182afa,
  0x91fb0cfc51856a2ca399860a7e9c99a478dc4682b5046cdd824154a26a5ce3e8590b94c15ee10a49c9330559a0a53051ae304e7098d82369e8f9cc46e0a84a24,
  0x88fbdc73478a3216c3982f794883222ff4a66611252b34858d9054243fe669caae8b1aea307347a4f1b9b84949c8556c06f5964e51a367346b049ba9a4dd29a4,
  0x4982592fa0c42ee61f5463dc8545b3c5187d1593346e9228cf72f8ff33c7ba4f7f41a9460a3e9f9374a48ea3661a4ea5ac89910965d4aa33e9bc938938e7097f,
  0x367bbfd1f3991222d1b3dd0a16d3738b043dd22458f722d1b60847449b44c83999c93a4d43468554285ca36221ee51a349b90a47448b9bdc8b369e4215123fc4,
  0x73424f719c2
          ]) (by decide +kernel))
          (br 143
           (chk 9 5 3 2 5 17 (p512 [
  0xf16a44cde7e4d448a8505053d031323cc35dd449bce5fb2d08d3b9113f40ecfd5067e87244609227e96c73878c10b73f4b418277398cf110736099a44bf636ab,
  0xa345a34459feb50c145a7f0f11d7fa86672314e488cf294c6474c335c52865d1646cd0cf19d0f3991ebb4594566d49576f64d5270cd2ee9258ab729292389228,
  0x45a34ad314b588846c14ad33429c9182ca61e55cf71bc4446d1a482a239b1f4c145836aecee8d26a82c3ca88a39ba85fa2c4292539224dca660c14288e65cc44,
  0x19b0f629411829bccd0f1fe8f8e844d828b167a688b60d043187345ac4cd857ab93724e8f26f29a0cfc49d499f97343d170b24e66a931d82ad43fc6f458cd588,
  0xa82c75830f0a53185dd5c89c9c182739bccc60c3cee26aa0c6c429228f9f8c512499214a52ce9fa6ec1948810c19ba72ff0423aa45faa10735288d99a3066b41,
  0xc829fa4a48123d1a414fd3792711641522abbf45ca2282c759e11162dc46911a414c75b448a727e45885336228d52851d1a27e55294919ac148893546bf444d1,
  0xfb1b26e608a7333dd168d0cd23aa533cc611cee334a53f4f7459bc339466791e11cb93c848a266e30d1d11337378a6dcc1f54d0ce5196b28eff274cd1337a0cf,
  0x2642068222d12c50b2318a2adb3426e5d9cd1b33c39a94ee19f570
           ]) (by decide +kernel))
           (chk 9 5 3 2 5 16 (p512 [
  0x150cb45286b66a72224cf26efd294e626e949830f0ff2051a628ff50bf45ac45764fc5d9825e5fb0f445164fd464fcff13f3061efd444a520a50b3c88cde371d,
  0xcd56459358d9053f482d753f3e9533dc9b98284956949faa9c3c3dcde87a0a9bd7c459567bcfd8a3dc55839aad3784c3c52b3e86574529dc55cfc3ebf5091969,
  0xb3cfca5939356790520a66a726b0c156e0a949fac587853d8273245562ce9ba4f0520a415113fd8b3d11a6686b88a13355a8a0a93054e5292827fcd5431b0e61,
  0xd1a41b3d531379194a6f0a59bc3ce61cc418de51c14848d70f5c9532a63b9cd57272ce50967284de7b9fe21c919823052384b161e17651c9d0f67ca49fa5229e,
  0xb149f972879569bb34a88a14e5fa848fd4243f5fe9b93c77cd884a724e532fd316ca27a9916448a868335105444fd468591acc53c937508cd59ca1519ee4dc59,
  0x559730f514888ff2acea5460a4e53fa2bf49fa1e7f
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
private theorem m0_sub_7 : ClosedState 218 (0x40002001000084000000000000000000000, 0x2000000000000000000000115ffe000020020000000000000000000) :=
  (br 144
   (br 140
    (chk 7 4 2 1 4 14 (p512 [
  0x3638a535c8599652c1d3eaf11281957514c798885d1469956bd6b86b91f7f98ebd83839847cf5129f23465a6a615297240d2b50d1f131a29ff0719649c4d628b,
  0x523e659fe9f08f58a6a468b1505353687f9f4a5156d72e4715e8a53fccb2e53e790a08fe7fc1cb93e8de389079987d2e483ccca28fa5cc955217a52c947d2173,
  0xff0936b9febd0ff4992eb10faa18c79994ea
    ]) (by decide +kernel))
    (chk 9 4 2 2 5 21 (p512 [
  0x9af86b90b252b2b7a4e2b62eaf6d3658d36bbfc57a3e8222e1e2f55f43c7722d5632d031ae81d7c67a06a2d045048b65c3ca0996ab5c90f08b5861eb935e271f,
  0x1c8399632da6b935c5a94d659796b80d5cd168231c85b5c85c4c31d966b9434155c944968e4cd5d7f8af2951e20eff514d7648bb56c98a4ea524ed72bc41dfec,
  0x2722ca5abf3110b452225a885b24d3a2b5d1e2bc8b34ca52ec52a84508a5aa93149e1ecb638939969f94d4461f555c961192c72e4b6aba5ad653b898938d365b,
  0x6b855863ab6af41abf330cd44e0e9964899919032a5272bed732c93b252344d4e22c4fabd5f11691ac222e5255b5c45c4d6b2b1a6528a55559627dae3250a1a7,
  0x263c3c0c75e91b4187a8ab9253071fed7458cb1e4bb08f1fe1e8b5388b12e45ae4cb31d561fe6ba160fe998391a8b5ac4c2fa4e22d7231c79332a2d2d5e57d5d,
  0xfcaf46a2c23cff41a1e9f5a87725ca53250f2bc439af030ba438e2a91969f50c1c2a53d2f61e2bc2bd529eb2cbb3790f0c957a7ea918ea98a931d93074c92325,
  0x728f2829fa5298c3d163fc832e485996c72bf030d685972a921649a8e81a2c7f99666b245c8de23cc74c9170f4b9331a67faa53d094a67553a843c74af335323,
  0xa9196478ba3cabc1d99663a947f90e66b243ca522953d9399a98c3cd88bd1aca94c4c97f90e8d4c8b92525cc3c3fb254e16b9faa699bfc6b9bc7fa527f106539,
  0x40d0b556bac90ba378bd31e661767d1bc358baa92951a4cc359768f02ea944894c5c8f4f4b917a7d4993d24e7f99733106469966f648cb1acbb21c939be1e31c,
  0x4cca71feaed54b2a768bd7c
    ]) (by decide +kernel))
   )
   (br 79
    (chk 8 3 2 2 4 14 (p512 [
  0xcb2cd7588d3314b12e6371f2a638887b2d0781927959312852d9a8bd26a5ecc47126aa11535057a9a9e67a14a428cc8f0cb7f88b83a3f0310b49dae8fcad6319,
  0x5c38a5b07588a52658a18f992e43fa062bb2c58a225cb5c88872388d6bd9ec945ca562d8ae4782f1c57a9a87fb2c5ab5cd62d49913587a471125b316690f2065,
  0x292c52e19a58abac740c018d6538c74a4b62bce28324c3fa2e1e27acd5ac1c2f516839962070f5c84ba52992945492d98c1cd7668a520ccd106b94a45152969b,
  0x2c4458bd9e853a1562d3334819fa34d234c4a19e840d4542b4d6266cac0fac7588f294838bfd
    ]) (by decide +kernel))
    (br 88
     (chk 8 3 2 2 5 16 (p512 [
  0x747d2b8c87fc641c4875c91f03207174ad2d29a4b8871cd4d81a561fd8e858c48f8fe819722e47f8792e31c7f4251f3fe326d8388c8d74920c9723d0f326268b,
  0xa64999234c931cc9118d241fe93294fe5390e489b5ae4654554c69992c71262e487658c75d8d352cb9959b60f0321e31cfe14d450b96999287c0e3e1ff4321ec,
  0x8cc24624c891035a0d2e48984489f48592e9936c1c96887236468787d2650925a849926d838298fa38a0d731312243d32425423fd3134d098c8552e63e34c911,
  0xfea143c8490f19c6429a529fd0b56da6648858ca5a3fcb94fc859f4
     ]) (by decide +kernel))
     (br 137
      (chk 9 5 3 3 4 18 (p512 [
  0x7859412351b4fc3099232497988e2ff0e2a09fb1f13f658ff0f2329690f2d67e95c1d5242c7120cab0bd38a168d3258e23454956469c4c71528720e55c2d228b,
  0x4855a330b212c95e8aa92641a330b1929294e5ac1d532b0975ca36379566b90f12e611ac419883228ab2aa628cc5923886b0d66148cc9584192c27146852ea70,
  0xf262c909e8d5ea4c7fa12a08772169713d726b94f3fc849c50b1235067e96b158eab142558e24d51947484d04915e821d0655c65726bc6c39a3249c83ca4e26,
  0x419313899243cc942c2bd9287c1cd75e8710713fbfc389922baa7cb4b57f86b2ed1ea2c1cd7549255045e98f235ccfc5396a6b97216aff35cb99f84b99f1948d,
  0xb2c830e246a162ed1933d0784865a349720c1fc9723596419d48f216c59686b64b1c858e287885a5d0f8387111e4ba4e6b0775792f0b41af42ec6b658cb85a0e,
  0x264c9579615065a5a
      ]) (by decide +kernel))
      (chk 9 5 3 3 6 18 (p512 [
  0x633c1178b50c6d6bbfd0f0de3ea3645972c70c945aa498a9a64c1d0e32458ea646cb9a0a9a28a5296d2238871504d6bd0d6236066388d1b4c9658bd6bcd67b19,
  0x2d458ff5dc1c698c955b5c29d2588847b4d2d839ad7b1f0255c90729cd74ae6241c4194aa196ca9c2d22388a68b630943489a46bc2c43d07459563150b3ea360,
  0x629ae8b14a8e9ae32d4335d0e6d192133414c63a1b4d2cd819172ecd7192658cb4fe823fd072e4d73492d504b535d118eb3552245311570f40c9d92b43caf3fd,
  0x244cd11741cd2859ae6d12635a16285ae5daa4a690740e168b0af85b1d0e264a52822ba8a294d6314571a5aebd9ec9435d924c86997255cc4fd2463a468d7172,
  0xe8745c1c1b68288911244ada1eb9069a63414794a48b5d7a2e46b88f2acda574ee879a50b818a0b242ad074c9b42d5754c9ae648b5324ba2d4c9a6aa4a4a959a,
  0xb252b5284c90bb7fa8a5c8a720d0b2eeb240d9aa9438a52f48d0e28ba06264a50ae6d9e9e427b113c99a54ad440d2d3c99a971534f60635c3c22e54c456a40e1,
  0xb45cc3c47541235a654e1e96cf42590f5c90f23ce620cbb0695c9b4b59ea53033c8af40c4bb25172d496992819034b523496690f0ea3e9325c65a832d552334b,
  0x1a51d504f2bd40e7a0d2a299b0346d172ad0e27abd2a44f57a43952ff10e66a1645dff1b96cc4294c23e95b0c25b1c46bb2498a82975e8888ff2e47198b4c64c,
  0x2f455a44fd11e64956cd15b29d7a9aa2e1568d48cf485a845053f4aca250686324a1818549165068a22e36c96686d2c664956
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_8 : ClosedState 218 (0x40002001000080000000000000000000000, 0x2000000000000000000000115ffe000024020000000000000000000) :=
  (br 80
   (br 90
    (chk 7 3 2 1 4 13 (p512 [
  0xb85a7c8589f13e47b0e4a8f8b0a530942e571723a4e4da8490711d8fa3283c153e11f8e8da818bb1469a32414619e51ecb20a7f84a6ab1d0fa4a5558ea05aea9,
  0x13d1f51d10b2b0c32e946678b115cfa5b42c2583fa0c83c75a6859866d20a34c3fd874b4ac90a3cb656c8498682cac4663e95cd63641d272331
    ]) (by decide +kernel))
    (br 98
     (chk 8 4 2 1 5 15 (p512 [
  0xd91e9f8f8a327e2f2b14e8391f15f2b132465770331c24d8f0782a2e464bb48d051ae7f20e24696c7d2b41e7b173c9072bd1f31d0e2e43994a9928294c962681,
  0x1b9a8ff18600cd632a0c7c379330782a7c2e29f8299208f499862e4af23d1b4fc14a36b8996064a27e94c25258989914682cb44a60a9f32503838c328d1d14f8,
  0xba234411763211248a948da64f2244489863c8fe85c14da6380e88a5d3f4c75184531c6d83c0c43d234654a8e9321754d3066a2524f66aff31d2711b1988f2e5,
  0x20acb46d0b4384542d4a990991c69e4794f1b53d2367f0913d848de213418986f4251f192ba3f8d65c46d45d76265174987744c6b51c1c5348ca1f0b52a83250,
  0x27b0542c
     ]) (by decide +kernel))
     (chk 9 5 3 3 7 16 (p512 [
  0xcc8f87a7c34d8e8b87f45dae3597653a046b8cba5929aa8c70f2b98786bd363234c7743c0e0e2428f10b2ed32585274f5072c6122c50b4a64a4951990b2e26a5,
  0x60c0d724ec69b2c7f7fa53211a6ab6b88d22487a5c3060a879a665ae47f0d732caf6189eae66653893b1cd723ca7968cb1823fc863225a82b1d760d65cb1ca71,
  0x2e48f588f243d1990a7c63a07299283c922831067f23c3fd06770498d99647861c6c8f828ff4a4f25ca7c619061870345c61c952b2d93540d1785a043f85bd0a,
  0x55a4682a5648c3b1a68f2e53e20a5121e8f2e5290b1848dec70da61a6684c0c2e4794a53e63cac4d4b923d3e63c86322575908a9e9491b56265d2b4653d90b1c,
  0xd3e07d2d86635c153121c98ac49595f1931c4488940844aa5174386d29c81829354accb23e5d4fb5c5c8b9439266486b9fe57996c3256a71ae7d54c4dfa8d1fe,
  0xea3b13162adc1c8f991898554fe0ea9153035c88519c932447f0ff429226d1065ca05ae2e48f4642071f8da56658a7a4e578fb1947cbad70579f4c32e5966bc1,
  0xfac482992325524153e47d31232a945c3ca7dfe55b5c89ae4548c94651329c8c9bc85aadae8115656e0e8c9293fcc718f0718e95d551954854a32ff8188c8c19,
  0x41464c9464a0b191fe63c4c7
     ]) (by decide +kernel))
    )
   )
   (br 83
    (br 144
     (chk 7 3 2 2 4 13 (p512 [
  0xa16acb09f8b89f8fb4c4fa067f0d381a223fd7f4aeca2bf1f34d174f9318ea2c3fa2e5ec9dae12923cb945c3e263fd291053ea4a234963298740d0595ae60ea5,
  0x14ab92a3a4c5254642c2465fe8bd2d170320b275eb5c45852e329591999a2d2720b0743c1e4ab26b192351693c4c82a8d7ab909f4484b1163b9963216a8f2ae4,
  0x10744cda2aa8fbfe3241e4ab52823fc710826d1827d8c888d
     ]) (by decide +kernel))
     (br 149
      (chk 8 3 2 2 4 17 (p512 [
  0x48189f49ca98293927d292523cb258a969054a596494c55ac1c2e507939ae67891a62b932d53130459e5ae6588f0671cdae8bc6d130ce2158a5cc9d7a32e06ab,
  0x5d1f4782953e8b96254b5e52cb1721723b2c46b1fd3e6797a1bd1f54d1923e464c95eddd8a658fd414b954c9c1a73d3245aac44456a62a8dae24434cfab165c9,
  0x235ccf452a325eb1e3893d64cc44fa06828478d9463252d1bc64a3696aae5ad7c5ca7288c8e3e1268d30c9f28c5ea7651c7e32c5116548819a651c6f2a6c28bb,
  0xb12064f99b57e3f0515281c8ca329e848bd103b2d1c699871f8284696a3b27ca95888fc0d471922e47cc98d88bce509a294b1bc40e3e47b4d
      ]) (by decide +kernel))
      (chk 9 4 2 2 6 18 (p512 [
  0xd6ab5ccf45a98a5ca8c5cac63e16a0fd2c6f18a379a698b2cb9838b107f4593ea510740b2430e530f1656b996ab0316073d53daeb51ae222d741e7a51af64b17,
  0x5d5341c13d22b14710e2cb8c83cc6663353587eb2c712e5629f11a558b92ad4a224b95e9234b4b515627d962ed036292d324d39888b18b414b50e358d318a818,
  0x720a646af60ea92362b6a7c6ccb2edfe9388b32c2ec8b46e6a81b14a691b6b997190de19ae63e838832864c4a1c7d57818bd83a2cbb32d353c8504c18c96a82b,
  0xa6288d4c51a1f039288b40ca5089a230f28ca0a634940d16b92ee0ebd08f94b45c0e32928fd5e9054c40ee7d1c56303658bd21e8291a43ea621e8d465059ac4d,
  0x738d843e945a0b06320c99ac4c3c8a31906b44d164650a0bcc9237134491338b5c6ba328988c8e228313879e46b45ae4468518c972a3989312de7ed041e572b0,
  0xa73da0b1422e1e9384d61e8b28ec628ec2b98982ae368d113b1992a6b146b8d743ec65c8c5a694540d0914d17d0ab918a5c9f5034111358cb9534a3178468d2d,
  0xf2620cb5893359325418fc94a5a1e8f865c3cb5324bb564a36290f0e643a9573072c2a091d5060a2e4415188b40c324791ad0655cf5ae1ff1b093d267a1f4a4a,
  0xf46d8a4490511ecb34cd71055050669c6c8dac4da46cc33b835e3262ad45a98a851ae65a3462a62414b18ca951635d0f48c3fcc541c6d7223b0523a7fb2d571,
  0xc90478fe8b46dae08db3a0c470b1116b7d2d071b1775b2fecb7f8619fecb87860a833d4148798b314a45768f33a1c6448d
      ]) (by decide +kernel))
     )
    )
    (br 137
     (br 144
      (chk 7 3 2 1 4 12 (p512 [
  0x54944f52587a467d032c3e6b1952b2c928a912d7a2c292a2d4a51d1f619415941534724d1695abca317a30e6aa58c852a828b3364643c8cd04cd14a85c9556b9,
  0x256af13f5a95e91992a914a4f4af5a99249866a0c8cc1d468b23244b3e22dfeab0c74f5258795627e670897fa523ea4a4f52547a2d6a264b
      ]) (by decide +kernel))
      (br 149
       (chk 7 3 2 1 3 12 (p512 [
  0x189356556528a551d8493cc5722468cd85314baf49a8cbb8a622acd7325192e616828c9197252e60e23463a521c646cb589252d48c8fa92b2c98ae465ac51ea9,
  0x4cfc5598a182c5829058c993270b141b3c3991e8d842e1289558895294f2642093f4c94a51a443267e83cc485a8a2651a42d35a9c9d8a53c38a171948c85a329,
  0x9c881576aa1c58a4743160a71918a53165a6
       ]) (by decide +kernel))
       (br 84
        (chk 8 3 2 2 5 14 (p512 [
  0x127e579170f2344291b055c8ca4c414a0a46ae4d73e9450deab2349320aa7a4acb35cb54486b956bd294cb26a63cb4235535ea6a5ac6c2bc29ae57a65a2e328f,
  0xb88291acb35cfa21eb932c43d7a2f19a5e9af6342d1622c9c90a22cab2347db0ae69e1965ca94cd619415a885a1ebd928b521e8cae4c714a5aa0acb83a249f85,
  0xa0a1e21e8b46d3f558834baf466ca57325085a5d051c58e6b97a674ce9a55b17a31cbdb0c8c40923055c82bd1ba0a0abd3f433e82d78c9f44b91a475056588d6,
  0x1ff35122638e2cb0654890e1ad2e33497519414c4a0c3c55a1f5323e3fe963fe36294bd87cd435d568fa1e5260a4c60f3f458fd14a9fc3d4141586b913f388
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 16 (p512 [
  0x248ea16710da6284f3fcd744a05161c50b0ae85b5d22ab1064c63a0c8ab2d616a50913fd764594142e0a25abb14a8b8794146a6455898d1c27b18ab85a5d1ebd,
  0xb8c98150646a320a87956157411573117833e826bb18a0cfccf85a5d72324b943c38a3a5c92785a0c64a0abb11a3890242d725a9ae931252d45aa0471578fe2,
  0x7914182a1e8c91985a2c11ad7459068da4c5047128a1223492a1289498890a68c8e285a0d22ab08ec3e628598e42a9447d3d41c83a3f5b2ae0a1bd07262929c5,
  0xc8a31cab858792ae3a1f4791ad1a9311a48d053895620a7d294ff35893c6506a31923888312252a25ae358412258e8c848914bc9c61e234795160e8b6290b1c4,
  0x952ae52e8f10b9296a2445a845cfcff4990948aad125288da0473182a53e8878de7f0ff448a62454a464a55792785a0c92aac41863a0d3255a3443d325591b31,
  0x6528458ee65abc2c4875157942d16a5468425259f916cd2344150f3590f65a952eb9116659720c48142465a9465a0a994688b1029909157ae506648a542c4697,
  0xfc8c97d0f83a344c82258a99112a519a9155822c7f4c956c518aa507341532529f51a0e33f2aca54b91958b2c1ad46066abe3635a4c8b15e628fd8c9fe91a8d0,
  0x1b22ccd4890549cff51a0c21d32849161165193349204fa13243cff17a133d15687a3a8926b1926a408991ae1e1ae4e0d70f42e7f41bc87fc650921323a28ff4,
  0x7114c6b051cfc39bfd121130914b2535aac178e23060a4493d2248b8787322d024243f90a992bd26233
        ]) (by decide +kernel))
       )
      )
     )
     (br 146
      (br 144
       (chk 7 3 2 2 4 11 (p512 [
  0xb1909f296b1478858d687b4d8e33421d1e63d35112ad120a9515a68f6b87920f5f21681d5444a7a5360f0f5c834d7255b5ccb1075c91235c6bc1f063fd3632a5,
  0x84ab41ad41622b2bda5a83455a9f4639121627d222325128f5a956cb1626baaa06d54b4c5193e2a4a343e83075eae4515ae649270555530ba39415864e55b5d7,
  0x85a225894b5
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 17 (p512 [
  0xea1e6990b40c9f6ba8647d4666af52910f83a8641d466685ed846599b4b18a83a8e22336534d29663a0610687c1d1f35cab1564b99a215ecf41226d87ac57341,
  0x272373d4f88146d2951ad5ae41cd723f4910223e814c90f4fa3c839ae87af4c713d5e8bd43e3e6589963aad8a27abd1945ab2c890ab1aca35eb163247c972acc,
  0x58b2c42e52a6cac32e06b506b90279a5af6c22450321ca36058b1919a00a22489925490a7e83ca521128ba7a994bb343355236ad4fa27abd13f40d9e42d1122f,
  0x48c91a5b172f4918ab5ea2ea322287a7d8a1698b952a52f45ea070f13d5290f32ccd83a5c5e99669a46ab5cc7c948cb28e93cac536526384ad734dd0a94fd588,
  0xb2932452c44989925ec1e1e46ca998f0f0996597aab968d74449f918aa9ae8120e4ca23615ab1458a3611b58a22d34b4fa558819a696a3c8ba8a5595289658a5,
  0xa5945293151c1d7a1154d44422c8f58a22a50b152a14a5865da59a4c4b152c1e1e294bd4249f40c52887a94cd589222c4a514a974fb2e46b913d41d7aa490219,
  0x794cb3427d629e91ea5878992c4588b163a965a0ae971fa52922c791867a7a8b1b493029548db115a9313244c9b498aa512cb08b35d071fa6591283cc454c454,
  0x6a0fecd4b4af5185ead53e33488af5568314a38962444b12224e50929511b0a3c40d0b58c6c42562a697a27e46812c250e47295a9f4162c74448f5281e48f588,
  0x2d4445925ab345aa1c9f2c446d9a162431b5
       ]) (by decide +kernel))
      )
      (br 140
       (br 71
        (chk 8 5 2 2 4 18 (p512 [
  0x588b3fd3e22d5657ad5ae13e7fb5c5ab2c41499c1cff6b86565a2c32a7a36844c2daeaf52c8430d966b8a92364fb5d6a32c22cfa32c0c65cac6b97321529fab1,
  0x24b529491658a690b4117b31175a08bd29663355ccf45a88d1aea923eab818a5638932958a870a927d7a1e4548da46ad5960d4c920c9320e7fa7c37aac7f8ff4,
  0x5350230ae682095a3683a2c7d5794a81b5c638c652b14c31865da7d23051038399127c819354c53f4331d0640c9fa4848a824ce07495b49d91b35cd5ae185053,
  0x87aac9721e4bc0c0d695af43ead5ae65a7c5e96a2f556172d732d3e1570b27c4fa16c513e4249ad3ccf41e17614087d0fac5212525aebd2a44f95226a81d8d0b,
  0x5d1c4a490b3fd8a
        ]) (by decide +kernel))
        (br 144
         (chk 7 3 2 1 4 12 (p512 [
  0x65beca276ff0a3419a6b91728599430c694cd7223eff0da7fa05068b216ab6b8ff2ac999dcae91a61ae59642c7f8ff61a664cd56d72349e8ff2e5865ab2d12a5,
  0x5ab6859274f666bd061a7d4d2a4fa9e84f9533b7f889559453fc276ff3e912415729f17227cfa93152ab5eb5c588712c5720da46aa4931fe81aad6acb10545a6,
  0x93d0d1f1414
         ]) (by decide +kernel))
         (br 88
          (chk 7 4 2 2 4 11 (p512 [
  0x5b2d6a7e830506619f4b92533327a20ccacb06546a7aa6c1d4b030a927d6a528858bea68e3454a6da27c8d5c89f07354d1cc71524fc7c4f98e27cc7a5c9d972b,
  0x45a12a511a21f5d54d16848e2cb0ee3699628c9f11a2a49f3e8a932a0c4
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 19 (p512 [
  0x8b1e6a1726ba44713043160f5323ead8d73168628a8db5cb941c0c3160a4690635b1c52a0a2950581b2c418a4adaff29ab96ba1e2e242cc48d2459638cd53f3d,
  0x68d08b47d0f41cc7a48b981d057a534504b94c5071ad7a63b14639566494acba98a518a5c8911dd56cb0b92d986d70832e5aea3262a088d244af295aebd0e24,
  0x8f9291834d42e56c52064cd1f217315e98b075ca8c18b055c893d0448d2596a1909171305ae65c143fe3e2460ac316a829965cd0606048b5d073069220cb935e,
  0x40c2054a7ea2452a52819f53e23e8d23f4123e27dae9117a6b91f26a52d25821af7f184c1988ff1ff0331d22830838d9575b08b0762881a6a98a943e9634d503,
  0x8a08c532e4e9ca76c71027fa5a4c6a662840af54d819e452a1e0f4b1022056a46c23448b53043e83ead4fd46a0477418235827d2254a11b0322481a0c409c552,
  0x3a6b410fd316065498e911fe81887c0cf331658a6ae493a0653d0930ec240eda57452af692d732c82a9a4242f8deab295ae35e061126592948d7293b5d3e7995,
  0x8eaeae4d783a4448d56528a7ce60a15f6b2966a574c3182988a747818b55b47fc0d5224c69dfd4314348cd39ad3d2712260a8250e06794f92931c4ce8618b056,
  0xd732c5e9fea6ae527196629731f4f91f40cc7558ae996a6ae5534112626b4f47d163049322d3e2254a2568d935275592747cff3f4a521661c0cc70fa37a7d8a1,
  0x4f8b92348485ccad3b45a7d260e25ca0556d7027d7252d751a44883abc5754a5e926294fa8d0b89f6ba3785d18e7d4196a9f40b142d51acb0c74d4975789da36,
  0x31c60a0622d1a6191b4ec14da1d851a5eae4858a2890b94097a7d
          ]) (by decide +kernel))
         )
        )
       )
       (br 143
        (chk 9 5 3 3 5 18 (p512 [
  0xb918811dc43e6290aa6bd1a634aa6a92a66b9966f22298898d748f8190524531334a9485ae8b0de7fa0a9086f6598b4123a65a463fc459fec532d03a0c5d56b9,
  0x4b074b86b34cbd4144462e22d05548a9488a9283174b90525c81911449228d22e58a953ecb17a23488c153e22243a2d4a44546c527e45a0627f4f22e22516732,
  0x3046588e47982792c5169d8a922cd69f8799d45c66b2e33656a925654c0c4694a4f60a9f08b33485828af4154143ca29a681a2d7a11a58987050f24796241c3d,
  0x86bc155f41d1647c845294132c8d82aa4af0ff45d2152844cae0ea36981219ea0ecb45c0c81a76bd2064fd9a58642276cd4160ea913f21d0554a441c48341cb6,
  0xdaed84528cb8191ab1a490326acb20666d0365a0e8d31483af68220c6f196a0b3441e82bd0a927d06afa364235d050b1415170308eb5d1665835abe8b58c5c46,
  0x4bfc736b83fd46bd40d8a14166a4289206c541e1e2a4bba3aa09fad72a6294bd87a2e3fe5a2f682c555cc4256bd15f6bcd4af98b574f92b41d5227c27e9e8194,
  0x46a321e2248d2d0fd91a1e9f15664c0c2455e52af67211627d961ff3d28ec283ab62ec9fa4c5cc8a0e87a0abda0b141129691e90a95a66493d146c94b4529fa6,
  0x40cbb7fc8c2068fb0c3d3e35cc919219a64a46ab4093eff3f62e53d331467fa0a910ff82956a99fb615e829a9aa66afc6cff82a469f45c4f9fe55848af5922ae,
  0x97a66bfc08a8334e0b1b4f8a0d24b69fe7ec5ca0c84cb55b5c416d6aea46414453fc8138992515535c4c15590511a87a44c15292332455a2d46106479ff05133,
  0x10334c9f0cd2070faca4e69d8419a8b4c93e2452148d4aff12288a434523aab2764ad3ba2a3645c8b17b114854a22ca52bd221a691
        ]) (by decide +kernel))
        (br 131
         (chk 9 5 3 3 5 16 (p512 [
  0x9b144998626281cccc507d668f28d24d96183052c49345a7c4bac243845ccc99b3e864fc871e58a1868e91a4f9e434ac445a7e90a1e6229645c148d47a961eb9,
  0x61d16424cd4530c29d0692a98289309e65cfcd320a8b19a8713f31c7750c66b2cfa3347732e6211abd21c693051622c693348d47abc1f59a45ac411a9332e7ea,
  0x4757aa518e486825155b32e6642d160b743266af30449a441f52e8d106579cc8592e4987346a2ca622c2a96c30666a53142d99645a367a9f2b6639595759d56c,
  0x88d0f28e86ba2c83468debd48abc458771bc835e8bd629aea307d1bc8b5e88b335621e54697047c2d333fcfa46842b4d3f11d6991d1f5168f314479168d63921,
  0x919a9119aaf46b1c378f2bd87b142d91642c85a5cf2283451a41e68a95cc54651d3328e67a2c9fcac45a3d0b08b678d7a391f5f5287d0c52f4fa31416ca68d45,
  0x511691639021c65227e4ce72a0abac705dcfeb68f063a2ce329468f21c422c7f4c8cd4fc5c8493f0328d6a54c3f926bd28d034a59232c55252791162ec8b24c9,
  0xdbfc16e5296b34498e67f8bd27c5e93e83358d33fcb50ff5aa0a83458a91fea5326622d50527c699224cb1c9094b5aa0b450a943d594754a64cc59689116222a,
  0x13b879a6c74a41
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 17 (p512 [
  0xf46f22d12a53f422490c2d651c57a66b24668c52262e2129acf41ab357a56cff49c6297b179fd05562ac5593f3d0b190f71565a65ea94cd1561e57a4fb165b31,
  0x7962484a95193d2168da7c8bc846b15efd17d5a6666187948722a193d4690ea508b889faa34490b484cd31419a8945a8cb12a5921e5212429ea249e95588a162,
  0x614455b62891444692231d9e9612225cb343348957a3b3d2662fa8e2e28d52ab161888c31124797aaeb4d235cc842c28ba1c8197b3d0f32b27eaf91f21528795,
  0xf175f52c588c1474b152946d348d72114c509f30f1ebc9172f5a691ae42d4d35dcb12da3c99905446da93d36c241503159b0963094e68b3d0334260a66a4620b,
  0x14694a9f109b0a22bd3c89f2954749cde414b108f1bd16a514aa32a5a60d332e1254a2eaf163031a6a391ae46090212eb61829f244812f98a18258aba61af249,
  0x1866591b5785b31f3f46d2723c939bd3f050b6269826199ab51358da52a31865ad7c8489f294a394c8c5297a2365b11657cfd274f8a528c5748
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_9 : ClosedState 218 (0x4000002001000080000000000000000000000, 0x2000000000000000000040115ffe000020020000000000000000000) :=
  (br 80
   (br 79
    (chk 9 4 2 2 6 17 (p512 [
  0xba2f238c88bb2cd111e62aee49e6291cdd4e4f50531431522529fcd18f86d29452cf430c939fc15aefd1020af839751d829313583cb2c1846b466561ca5d4ab9,
  0x8a81cfe4e4a43f95ea523e57a37230832bcb68d9a261cfdaf0524e2b5621e9052c527819039e842ac505244813f87f10a912b4c3688bb91d24f7765a94d12127,
  0x87b2c6298e65c648e91d81c7c2772b4758b079e8578912be0ec50914ad8a5d8a765840c7917ea2a74852b1a265a4248a5719a68d129d2b83a945a852b1c359fd,
  0x214815298a6ba4624cc314a62a9e0eb507720d4a1b4a54b4af0732ec74848af419848fa06968579763a849dc94e558a3159650c4edee87d6c7f18a186a52bd41,
  0xe7323d5ab10732454a6b98b1b196162d72943f9aed141d5a62ca46288f315ae83a6465a563ba0e81024ed34ad968cb1d1b4a55a409f4294d741ccb5698a85073,
  0x3dc23dee1a75923d5a1e4f78ea94688839a
    ]) (by decide +kernel))
    (br 82
     (chk 9 4 2 2 4 19 (p512 [
  0xb11e39a164bcac62a7298885b2cca95c4c2059612b40b2cc58e98719638d732d351968724e8f8d79f90f47c8fa1f5b858a725d87050f33d0ad4ae3a98ac606fd,
  0xf46d172639572b063d34974b5a26b972c308d9fc8568902328c741cfab190c1443ea29f963618f744e1644d622148f2621e8a70b2621e8a625d5a44c74408daa,
  0x638fa23c7f81ac44dd1b6890749cc72bd8618f3740d971d18e81afe24f0331d9e3de9e3f95f0b0da68a5a1594664ed111e9fc0e3aab9586898e394b4639723b9,
  0x79ba3da26290f53a3ec32e441b063292261861338fed70cb35ca70cb3d2686536ac49e9121b4816b9f60640d27172c7266972bc9e8cb0ce4b97c7f36847b2cb9,
  0x2658e455a0e32a614f4464b1aec9d35658875c9944b95662a458e0892463eab23e2eb144a6da538daa5b2c87887c746d6659643c489b66e2531d8fc2c0ad9cc9,
  0x6d66565c94f210b1244a4cb4c6186630e6878fe773686326e85a14b52e9092664bacf2952461c6e3a2c447b0e7e4743fa1f271cd562ba9ab2c89aacc30ab6897,
  0x74c51dcc381a9c3463a5ca0431d8a2b241c1ccb3463a40d4b44d8626b194b496c4e160fe8ccdc676b294c2c4b996c712e3f8ad47c0d632b1a2106b142d5a0ab5,
  0x444dd076897265c0c44d3d475964f60e7b863d643f9ee8998b0b30cc38fe8c88f55c75a252c47507688ee87196a1bde06911629491d30e3630cb14795620e65c,
  0x4c95a4bb2c4192e478b15a90e48d078eb
     ]) (by decide +kernel))
     (br 86
      (chk 7 4 2 2 4 14 (p512 [
  0x95887349d1957cac9110b35d0e2a5ee22ec723c49aac55c6e2625c7d425920da1950ed10d743c0d3221687424c94f4f7266525745902a90ac723d0ed140d62fd,
  0xe875578934a447c0dae3dc4b8fa2a9ae42ac46ba0e998eb4c4ba46475293e879314cb35d0b32606475a20b449b5c9d13a524d12a90b1d3249b90753cd7368fb2,
  0x34529324c725a990d732d9e4bac443c8925d96478b131d0383826596c73
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 21 (p512 [
  0x3cf491a0e1a6836b82ea9cd343c74858479cc8758cb4939ee22441cda7f33da649c94c1c68ac29748e5620e93c74511968dac54e35ccb252409a32b9fc0e12b5,
  0x7e90b5c548b12a47523a828ea91a05966bbf53a7d2528991b1cc9f90aa36ba563448f99e938a31b67ed72566bb0e0630cd15491b42c252d3369cc8712e33dae4,
  0x60502c57e8910b995a0acb41cc50cf49c62a4461a9c48cfe0a83c0e129d058b2cd7369134843140ca907f53c3faa656204a91b60618f272e642cb23e9186d30e,
  0x3154e33c6d49d3723a61cfdae1527f25cb940c9aa1c8124498b5c23a814eca94b903989316bb0c6f1350819ab2d8e6b861b2cb954c4c48d02549726ba62a7129,
  0xd326130795891324812bc408c648cfc6d48e2ec523a55a261270733cab938b94b8c52acde33a8cc1d86474c317261b2e06186af08f49897618deb954865aa481,
  0x4a464760ea308ea252382bde0623ad1193094b43698e8914f6898ea0c8e323452940c8198e344f731caf9fa9a8923aa094d68a072314d475a29ca521271d4f52,
  0xd430eb248d3446ea2122877ea125050983a9a4dc2d989072454191c748e84cd09ae9b51d82ca5a24fc8da4653c74a6c2c7e88ebf5055387f3f493489e47e8914,
  0x3294903345624a5533123a8591d5653d84a0a244a0c8ca095e84a2448e0a84cf62621705475990bb418388948c48967244a09233f44aba5760e4de470528284c,
  0x12ec312e69986871864fcba9111e9491332522918e62451d23b234393784b2c4152e2c48191891c5ca989ae489b5c818a59ee89b45
      ]) (by decide +kernel))
     )
    )
   )
   (br 75
    (br 137
     (chk 9 3 2 2 6 15 (p512 [
  0x3d96a392b85c9c4590b93aae0ab91ee224ad549272ac54b252388a0a2433f3dd230e30528a9690afd688ab56c588cf32d0e32d3b2324693c4456e7e93c15731f,
  0xcf244af4393afd0af58c26464c53d3455b4648cc261e23caf1ef2310e84c3d5645c8b9a2bd23283c9c216b721a08cb0d19eab70f11e20ca3359173f197072963,
  0x63a8b670d64997a8ea170718e94b44649a24191efd548a2d9c6590647a32466130727e87b44ab45ab467a6a52c9d7e9178891732e4e2f48b2bc30922588c7178,
  0xa2d06445053f53121596d128296a1e1933f43e0e678ab584a1cfc2ae7e8710655a9463956ac9599a90f94c2448ccb63956fd688c73451d1a255aef0942cfd5e8,
  0x67e30ca93362317242a9a5247890d149d23ebe30ccd424a993a5791e639f67e213194861e8b0ab2f8c72acd6829113f66221ccd4168650c678856390f949ac90,
  0x119224ab2128894b3f0733e91e5959a8e91d3244ea2463c65fa4a60aa9123af847de
     ]) (by decide +kernel))
     (br 92
      (chk 9 5 3 2 5 16 (p512 [
  0x145e464d503206d321e54a2f232b632e0634e2ed17e86b27c25c1d0b32c3454158597038282a4c2568defd44481917c5a4e1171d49e222f481d048b82b45571f,
  0x16124fc4ea7c9fa3a9389f2259a4e9f42e8cd57962428bd116854ea3c24e7d4f9214ea3a58a960b071965491641d0b5e8d1528cd42c485975b22e1e0d643d96d,
  0xacb21e8c847a2d175887d34c57a2c24c9f3e91e7921f210bea30f3315e9316687d528ad2f4334a3312221c8ba409f4588934657a350fa1453a58a94989193ea,
  0x20463974549f490a3a3c986a509ad04a240ccf22e429d1a26385140d3a584c33451d52c9c50d5b8787d1123ead29d0be418d6b6a964e9f10233c894664268a16,
  0x45493a6504593e6baaa949185e5316748a9ac3d23a0b34439ee21d553dd4a408f766c762213e859a6185fa344618e89d1852195a943c91d52a04484d152a1612,
  0xd1ccbd2266e464cd2ae5634c55c3c589031914612045ac50a8ecddfa14a8582a3ca88cd103512963a10a812966a48c4aea2b0a3c6b1f6522b51d98890d54d146,
  0x20a23a765b13e67a2c5293e458bd6785694a9f232cf45cd72b0da0daad3350a474c
      ]) (by decide +kernel))
      (br 132
       (chk 9 4 2 2 5 17 (p512 [
  0x2b447110e588f26487d5290aad083689113455ab594840916b547488a3a894640829f40d9624c7d40d16ad2f53a17a5116a58cb463857474fa588d196ab51f07,
  0x192447596ab44665aa50c94755a669327d24248af58e23aa99f4498a52c6aad1408d125a3ea4257c6322caf27cacdd4e6ad2048515abd0fa6892b39ad68a3345,
  0x8919b9576f11d9b98ea9cfe4e4a4577b8ad4450518ea9cfd3187d0c51d7a5596a589440f435464c35296a58cb51ed115f18c8b68a062b4711f4c34f8cb0b79fd,
  0xd141d55ac7186489474dd0f3987563ca41d56a5290fa18cd294912f4b28127643e961ccc765cc5061acf74145eaac38962b50bba965747232414892d4ab1a682,
  0xf274dd3f63c849190b9b9378789d1ac4092d4ad3a5854a7d2324eacead93a7c10e4f4ad6a10e7b9d427e86a50d24fca42450e66c752d5690f09f93a1e5928e9b,
  0xe93ad4852941f56a5287d5693f9b9b430c877b95a9ba2cb1a0623ede57d4d4c48ea3e4e4f444aad192461e555539fb1c7ba1e4299a3ea8a56856b3d3781847a1,
  0x1e
       ]) (by decide +kernel))
       (br 126
        (chk 7 3 2 2 4 13 (p512 [
  0x944cc421ecd8ea0a43c4fe1e32e2e98b349d9163359643d1747c766e52447c5c6591d4fd1e9130e56194bd49c44c1439c5c8e92d45d1e910cb5690a8730e3ed1,
  0x3ea529d2b46124e18e82a52476a27d52992428af105c19f53a810fa204a52b552204878187baa5512063e4fa4413e81a951d5686
        ]) (by decide +kernel))
        (br 130
         (chk 8 4 2 2 4 12 (p512 [
  0xd30c3a8fea51023894a42ac51e2d441c7f56d9a5acdcab44893a1e238cf335079498e83054a94c3219511e4c334cbb488b511ccb1971f55a3c5e9759ba263ad1,
  0x67d4653f2714a44552289161169d4f854c0c8b1169f448a58cb0c41cfa44a5640cc31d09fa5b27206471037b96530eb32924e488d623b1d062ac4c80d21682c,
  0x95c441aa242d288b355263921528cd12188a7a579f53f3b0fe52844b3519295528189d15e528931af0e3fa
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 18 (p512 [
  0xa9a634dee98c5c2430f66929569129f65856a6eb5246ca92343cca23d23a0b3465b0cd32f46997a197892875556a95a22a46693f22e3a2a613cfe4ed12bd571f,
  0xd3555439d8ad23e4ea511e38b0da22d4ac8c3336cad115acb28c2ada33320f038ecac4fc8b5493e5ea2e334224ad5a9a7450af4c59a2b66a18457ab48990aa45,
  0x8b2aaa50da50d0f66b44c342a3c668a534c93939534a55e0facd121294cd45c4e99a7d568ad485035ac9c9693f4dccf908c79eced968c896a6e55c9c93a873b0,
  0xd9a7ba0458986791d5a22bccb30cd1448d320c8b1528e99acb3e848ab493bdc6b1a2b18c89d91757986b53348e97a45d37165968da9ba1f07668cd61b46ea334,
  0x54e8a0c85029f0c3335163dc9d5493e194b3ad4a540c5d967d09e4848740ca93e8d631d0713a54abc915697a2d5a28918e5496a379161861b46534962a506522,
  0x5b34bd638b517a33871aa81ea94bd2cb45028317a668d322d3a334c93990345e52474b516a8104e4c59a2b64281aa47b857c1d0f908c3476068b01467e1ab34a,
  0xd28619a42a465e965a23884b21d5a32ccd1a2569fc68b3c56a7cbd05a99a7f33da2555174c55a5ed14e6344af03532ad45726a5b5a2cd94848a0f1d0d122e0e6,
  0x439d4aaa62991164f4cda1a963a10e3c932c70fea94890b10391992cb1769190e27c4390ece6b15240d1d49d4a1cc9d57d542eccb6685f4889f43d4a57cc60ea,
  0x796893e1ad322528b2a55e2070b1a445a7d4a21c116d1
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 85
     (br 152
      (chk 9 4 2 2 5 16 (p512 [
  0x740e823453f14acb10737638d732c689968917d2632d4135cd15495d295590cd3cccd03282cb44c7ba668197a0ab141e5a2d723e658c77b96599aa681cfe231d,
  0x7f2d5e891314ad29cd7087a2647a6acd6891b42dae994a4cb7ed045684495ad12e57a2b53264c846583aab4890f232a65a219c879aeb3a67595e8525a30f4fcf,
  0x927f4b1965e946d3196c91591e4bd335a249ca928ccd6b90b65cb6a7112266b831532cb1658e1d42f8da99225a21a2cd8186d548cd22668c9cd740c56c2fa9a,
  0x31d5a15ad1314a3c4d7a32d132a50317ad14487b98a6b92789ab450c91b490f52a4664b346895262889ab4d285cb440ccd574a965a76ca19631cbd99da5034fd,
  0x4a699b275289d2b421f0b659a6a5066b2cad9aa658e648d72fa91a5a3159313172cd1a2a35e87bcfe07090ac932a5689722e4cd3252d2069d628a599a96a26d1,
  0xa9b2c8fc0c81a8ea9af435cd38f95e87a265a59640c8da3ed3a9cd414ac7659526bca45693533
      ]) (by decide +kernel))
      (br 145
       (chk 8 4 2 2 4 17 (p512 [
  0x545d960d14aca9295fa88c749f95f6545e26314bd0ae8ec3c87c0e82b91a24cd091054467ea319a96aa5172f6ca1a71144d0924c5793a8d94abd27ea98ea82d7,
  0xf91f32dfa3de1229d2b13f43d8ecb464f708b3f5a281c7e3a3dc688d12f58a8fbf50989ab40cca1c91aeaa27ea731f4ae3ab28a8a231f45d8a27e818918fc756,
  0x3a2b8a520aa90b6d109e3bb1503878c919a899a62e20668c74c55063ecb0c5439224450f5253540e3e8c90f6597b3de123dd1f43c47e1e8bb44cb89a9c1a5968,
  0x43d3fa08a7a7f992f62313088c75415ea2f1f19a17a69a94913363e848c52c2bba3e6918e21dfa8ca231d89896c450f47e8217d1727f1395b444cc9342443cde,
  0x8ecad0905f63a2e
       ]) (by decide +kernel))
       (br 159
        (chk 9 4 2 2 4 16 (p512 [
  0xbe4e2f58a60eaa839b91b40ca31738131c5aa3d33958449230f09e9ee3d8eb1c9ba3a64c0d962229ab44bd034b14b9b2e0434b2e2625689a2c5f17238abdaf09,
  0x434a952914168aa24e848d04d14488152c7596175392a481a36d132c314d13690e2f8898294a64c4c3463b1fb386b9a281d448952666fd2a6c0a1e54ca1c3c5,
  0xbd12968c75ae5048710ec513d5eae5122f4d71339491219c3b2a2214091f44ec64ce6ea6b4481a1e9390689912912e54b05041b34ad688d75c8bd4154a13544a,
  0x226ad4486899689c754ab9093c848769995968d11a75322c2a66eaac754aa0b5c4883b91f1c5223292995b349baf63a08f8f881aab34b3af68216b412758a22c,
  0x8757ccd051cdd4a34d0f8914b36d05a226420d6aaaa94c53dc439457ba2596294b393d3368649b2c68c7d5a316271d08995d1e488cb44e3a4751322e81946c5,
  0x6904cd95412f59ad10ad668ae2d4bd57b143495a12d89946c5579228929e1b4bb9395e898d1316a6a5
        ]) (by decide +kernel))
        (br 68
         (chk 8 3 2 2 4 13 (p512 [
  0x632d032e4bd27ad19388297ad131d1387863b2d137b8638a3512452131421f59a3a0a43e3ad1bb882d0d5f3dc56b1c2e51e50c8f5a85aa3d554b54a63b469b09,
  0xf45ed6c63a1c408bd40e1613abd13a818ea958a47d0f2a5055349397a43a7a22e3aa56887b9a6bd4747bccca9a430f2b43457a3452b8e8bd42a0a56d35731119,
  0x9448896b44c5529435041556a549222868dd454ad1256beb2e3a43cb091b8ea962644c8531468a9468d3443c85730521610b5292327a6ab610254d355b8e9352,
  0x32cb934421d8a43d73131025693a34572578d147d231d04de6acb314539729aa3a8cd450248a
         ]) (by decide +kernel))
         (chk 9 5 2 2 4 19 (p512 [
  0x921e8e9298cd450217a28c8b8eb460a2048e946d140e12102bd1b4ad1164210a479298ca04d243d4b28cf70bd4850f316168ed348b9ee49d3d3de9b1941622b9,
  0x15191af5b44e1611665a45fa344cb04ae1696b449150eb37710e4898e21d974d84891043c65a2345230923221ccd68a2656d55465971112788b5e3aad087c2d1,
  0x194ac917e89b88f2de879397b46d3754cc7a6b461221e4669ad144c2f4d11e8bd8ca56c5087a9a8744da244cf762a9c9ba3293b5e231d132429225552d1ae2b2,
  0x5392d4cc94bf490a230b115af1910331cad8858a6b93326f0f2665ea076326e87c6c47e6643d378dd6c6ba6f4d20699a868cc9da259c8788e8f10347c7d22267,
  0x32461f09348812448ad11964388b10b4390acb1514458b2b3b89115584a0ad11a28890ec5419134250f4dd170c268a42898ca889a51e44c2450f68c2494bf445,
  0x609987916a5b34a344ca59a75b29669d362232c89a572710e6698e93cdc47a46124dd0f49c2c98b0922623d024cc451f9687f2d214d3d62a648b2d44796302c4,
  0x79b0879948c74b54d5652982a044ea2e4090f2f5032566ba3f4d56e17110c197b1f3b91b4191b6b9334d4bd51c8fd352193a2
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 86
      (br 90
       (chk 7 3 2 1 4 12 (p512 [
  0x27b8af1a6499cc9d34a7c0fed7549124593e62a6483a7e1d5a213a9ac443ab44d21a2cf8586d05947926d18e83a87d8e93a43e524cc1c688732749988c8d3f09,
  0x8b0faac9d56111632c8f22d9a1a4a58d2d18ecdc4589329c4991253a14e6344a947d14669a24accf85889bdd0f40caf34ca481a2e57a7441e4
       ]) (by decide +kernel))
       (br 100
        (chk 7 2 1 1 3 13 (p512 [
  0xf130659cc8f6b866c9cd7839074490720e65abc8b31e2633c83926bd31c8b84c84358a924d964787d574bd18e5ec260e458cb1971341d1240c57bf458c264719,
  0x41c659e43b89983a3e45b346bac4c50c54cdae9d99a63cf435e8258bf46793a58888c1c935e9161632b63c242f4a9a096228a8332c4793b2d8887324c8b8498
        ]) (by decide +kernel))
        (br 140
         (chk 8 4 3 2 5 15 (p512 [
  0x31f424f434b5a281d341a523350da3450a1e68a43c3b3dc7d8e90e5155e25b079d845bdc858989f22e5b2272b4eccb93c44658cb58bf5063121e48358d3642a5,
  0xbd2765911554c5838bd899070f2399126b1f48f091839971d1ee48cd41fd2d3dd0f4588b41cd7489354486d47868c74cb2bcd74ec9f9ec446bbf5a618a8f2e54,
  0xbd34e128923a22e83ac53da798b53d9e6b89b9ef094f8892455e3dcfd2aa3e9377ea86b914e41d3731e3a5ec246798e870877bc4c7b8b93a8caaf41c8c26b092,
  0x89883554d335d622a258cf5451633b11d4997955506515372f49d1a25ea43b13a85eb4caaa0d0b4d84c1c3c9ee8998a1e48ba6af744cea34cd21225caf4757e8,
  0x14323c7532ca70b63f95e9334c8ea0693aa61f4910cba5a7a791ada6344c717253922791ac54922874192722d2d
         ]) (by decide +kernel))
         (br 135
          (chk 9 4 2 2 5 16 (p512 [
  0x98f21a7551e485a232d47b441e51e21caf32d16236d132d3f211ee3ca0ebd3fc2451d352f4d1aca520fea5a2c9d7eab64c4b13442e4d1ada1c47a52c3c250713,
  0x7ac58f9311962465a32d5e839388ea52b109a9466226a5145ed2a507baf4b13699ed15cbf49b8c5859762c60e50c41b34b10994f963216589d14a14a5a122736,
  0x695288e8873cb44bd486b71f19a93a3a31d29658bd8fb14948c2b35623a863a5b3147465528cd4755e32c1866221e7e67c75a211d334e7032a44399ad123a689,
  0x60d59486aa49d354f6822f4a7a62949a265196689169fd044589faa4c74d52165a07554188b28227d4a4e922cb11e56d3ed13cae42bcbd214d121cda264bd449,
  0x4c5ca4439a29fcdc35a3d06cd1961967321e060fe734fe6e296adc1ea62bc794ec749998e596964850327c90b1c9d6593114b2d58cd368c9c7b91d2bd2732931,
  0x2c263bdc8725a32906b108ba45077b90eaf132489071b57626
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 14 (p512 [
  0x317a4c93e79579454f4bb6787942c9f15e4c92736977552766b9772d5284c9f483913a520ec8a9483a867511e579032c42b46e9a98d543de9a83cb458b3e1321,
  0x8899295511c4fd3442662284ac452bdd3e25ad72bc6bbf527a097d20e7b9a24c94a7950423d7935e0f098ecf423c938389d112a724c22cea18a3d7223c9f2649,
  0x4f88dd24d13f84f89ec72e4da795890b32c688ae9cd2763ac65b091728491120e9f9fa35cd13f4d7532b87f33c63ccca5252fd49c83c244ecd135e227eacb2d5,
  0x7b8b161e2e28a8eac60611f3de6224c9191ae5a229551345410a3316bbf49889bc74698389f3454335e4e24d2b12b83c740ceaa2fa7dee35cb4d754907320ca5,
  0x49c8ea6293a670710a53b44528cb9395d32e164c53f28a63b2e3a4fbdc4e91633c678fe5947c2fd752222c839e4b91944593f2d52ac43fa064c9221cd3ed713e,
  0x4c533
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 92
       (br 135
        (chk 9 4 3 2 4 15 (p512 [
  0x4d96418f232f0e53849512c46897a62c441f5438ea9b098c89e94c3459645c1434d1e62c660e534d141d5b21298af519908cb02f45996531a482d6c7ec6626a5,
  0x968de1ca6c653f0927a2c43de62589e4652c2588d3478f72c6629ada5962064fac53523a27b4f47692d13160a3dcb11e4bd31432e9e6896232e4f05888cb3dc3,
  0x3f24e4148b47cbd4f92653a0d0762c44459126299e244d12c5297ec643a91944d7a4650b49a4217acea32794e96222c8398b19163875381c94e830418f2cd275,
  0xa0512344899a2a7262af2629d27a3ba2668ac44e99658ddc629a232cb64ea7e46fd11634d9658ab62448f03e9a3414f9228324d9a3444191627da34b47d0b5e9,
  0xd032b681a0c4ec853e8908b314d15ea52345624c49134465cd4b14a67e22c65a2683274d3678d314e830d18eafa5860b5b0a968ac33f0795e9a7310a927ca741,
  0x20cd132c0bd41e751e6295d4851f3159613ebd2751707103345621974f17a68c1d3f23048a0d521a283d05215e98a27e9097a81d05614e8bd4d4ad9b
        ]) (by decide +kernel))
        (br 145
         (chk 8 3 2 1 4 13 (p512 [
  0xa5066b8dea782a7c4ac4ec0cd119ea7829a652420632c4d4452b3b118e8a534c3c9a62949d6397c4eabd62314bd0bd6b9ee2f4d729d060d68322ccb37c153f09,
  0x2951196d347d058e8d1bb863c1519233171068299ad10af8cc4d62fd19640cc53dc62a79377e85ea0d3f11b9fa9e37b5c8cbdc4588b5ea570711622d7b1f1a22,
  0x746390ab0a3a24d294e4499e59a1651923f034eac4628d1698d1828d39f9050a520e0e9f9ae65b3e063346697a32d8f5d40c47e0b3f99c44899a234d7a9aa525,
  0x2744fe07612a437b44a4c
         ]) (by decide +kernel))
         (chk 9 5 2 2 6 18 (p512 [
  0x3468b4ea30910233c4096267a0c791bc58a7e0b2122e9491744e8633c4799e831e606474bd41ccf19ed326a9dc166620d1734c419a6cb20a69cad3b93c454b19,
  0x457a2f50511d8293a69b3dfa2bc9f41482d3507628b12525197a44d62830834085d2f57517a856884fa165ea06c305102368850da40af4459471d68905b091d5,
  0x34d52144883274d1133a3a6e8ea4e526770724289106ada0f1320e51844a7c9129ca34189329c9d82c2483a0a13f07226064ed2b474892970793847c1cd799c,
  0x90a1e4838f29f34c81a26b14e87d2249d5ec4461cd7ac98608fae90ab110b0b3e90735c69916b123e3c8df0b4e8d141d7a14c84a0c794fc854b051a624f21839,
  0x39ec1d3e0eca4a7a106855ea522a4a322c898eb443c88b23e0e898cf49d1f0fa4eb5e0668ac428c833e841974bd688f21cc8118e6b9e49d58a7c1624fc0ca9ae,
  0x1a0c6f08313d2b17d0244879244892e93b08c41916792166f3e829a0c8fa8c6ba2d7a1ee459132b4fd8a0b64787cce9ae519166f4e8bd35c3dccbada4e6b9bc8,
  0x388710e5e9bcd33f4658cf11666c1ccbc3abc8508b22683a0c6f5ea9c9fb1440d9a62a8c848bd22d0311681a46822a4bd888cb90a751232d5b4f5031ee8f8cb8,
  0x344a9adcfc24541639a22f447b44579473fc3c9c889a23454985986316b64fd49345633309d5eb5c1bd4614d5b35d7a35c459bc5e95249916531166ba1d3b218,
  0x3457a2746baf48dac6aafd08ec1c3ca8d7a49d071e4b49a283c7485bf54b0913a658498a6bd2c440c8b42a9d066994951cafcec66aba4ee57390b618ea323c81,
  0xacc9c9fbdc57d37839370e6449a353be8d128cf7aa84591251c1cd1a0af49f931262a581881cc44593a4fd3147cf2b12d31d659a2
         ]) (by decide +kernel))
        )
       )
       (br 83
        (br 132
         (chk 8 4 2 2 5 18 (p512 [
  0xf224648d75a953879a44dd4d68c74294896898a9f8daf4459ae0f3052d49196b2b2f53e10248d9e4fb2d1b28c3990e6b9928b8189bc0cd7112679af052f6429d,
  0x3e6e8d8871629ba8a7329b1b28ab294d41ea6cb0e296b5d6b2106b23d9e4de46988694746b0692e90235a0d4a3454522283a6264a3d8a22d03257234c5ae1a2c,
  0xc51fc9599662c1c5acdc32cbbb799e4ae372752c0c688d10f747a6ed31e507529236282148168a9499225074190723a968ba0e65d42a948390ac5222d75aa7c3,
  0x1b56240881102226c62f9a48f5a9374158a26e9491f0f21f3310e32cb54ae6f278e8cf43d638da944151e20e0e643c1cff6f11695b3cb0a3623efe64c9d6a32c,
  0x33d3114621e8b24d2d39a4e514a9a4f4d428b1214810dace98a878396521e43cf31d4b646b51023484d5186943a249126e
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 18 (p512 [
  0x66b8c911281232d74e845b457a44d8a10543d2362c0c9f1a68923a20ac53c88ecdc8741a0487844b4d22610f2b1528cb35c9b97a2c53534596206a562c3e62fd,
  0xb59390562cac554fa4e87d0fb370794fa760b215290532493a064ce4698b5c878d144d0743cc58e976a50896892b2628f6b8ae4ea7d7b1109923d22618792a59,
  0xd4cdb1d1223c96a475054c4d7315170323a2b73d18a9d1b53e4651d3146b98a8b81cd444c9f13e10c9d6b1720a3c8e662aec4f8cf41e668b85ac1e061e51d0f2,
  0x206d744e3a11789ad4993249ba26949af234d47b99331628a93dc44992c32451d0b581a2e64a6ac54e95d1033d2ce458b38e61cd16b15a88b629b48c83ba2698,
  0xd1d4d437b5c5eb16829d0aa49cd746d07344688d33eac54a214cb24e8f61864b0c3e8e2d74ec8436a4e968fa8188bc0d2d9192d2a6949b4588d27d35e262a66d,
  0xea520643e26344d78e92b44e4644e0e4f51321f076288ecccf71966bc0d3513e3ea7a4ce3a40e573752ca465a3a51891b5d07388a5186d724662a7d1341d2244,
  0x2867a0c8b5e91961cdc9b82b58a3a46c87a488da4f378c8f747c8723258a7337819375e82f17a6b8791cc838190322cbb4cd078ca733718a23295b44c59bc6d3,
  0x113226bd256c5045b3dae246d75e8d762c6c4591b4b52340c9f6b92721c8da3b236
         ]) (by decide +kernel))
        )
        (br 98
         (br 152
          (chk 6 2 1 1 3 11 (p512 [
  0x83af4d14a4292a56597a899a2fd05068696b34799b88198ecd3dc63a259640cf78f91b14ad14a626830b2c1d7a8991640ca287351af622c9
          ]) (by decide +kernel))
          (br 145
           (chk 8 3 2 2 4 13 (p512 [
  0x723620da31d8287d27c3ea268bca51b87a948d8d665ac21ac3ba2cde35d1f07d84c0c5ec5d921965ea4d03206c945c6f8788bd2d032a35d5a99b0e3095066a9d,
  0x158e6493f4d51740e3640d2b47c45a5683b1c8cc6c46d2b39b5e6e3449f0f2b527a7ea644fa0634505838918f9cc4fa0e8cb1d4194a8c4adee8b839a0f3746cc,
  0x6a9f2a2ae9a24dd63236d74f83493e911c61221289d45fa424fd5151b15182b463a326821ae66aca47e1e42a0c8ead4c988a64689fa8897a4442f8a256d034cc,
  0x1114a488a0ac746c5710f418be31e2e2f5ae930bb4891218e66a6e8da25064acd720e41a56579af111a2b4c25
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 17 (p512 [
  0xe97a41843a0da313878d11af491495e9a2345069f11e8db0c578cb292834f9863ccac8488330d478289fb44c745e2221705a6c3ca683999193c450941c665aa5,
  0x8619a45a04894fa0e0a56c5da225e9f46708b65a0e18e39a45123e917359e468a068f9961a4828a25ea2e914791d07d8ea4f054096954d1740c8ba44bd88a0c8,
  0xcae162f4489a23b8e9271dd8627483cdd135919c4f8bb275027d08948a06103511863a1dd867923e17c8f6888da3d1f4dd7a17ad14ac68a528d9ee918e87349d,
  0xb62248f8189120447ad5166f4e9b4a291d9388b245faa68875d5458890b32cc326e8e93a61a242ecc22053a6b2221ac8f619465108f488e627448a3c6b29a4e,
  0x2bb32c838c844a3cd722e4798e834996a20e9111e2ca2420519424c344a0c8299a4163e66449c150983ad53e41c88abb0326a93c5c13d0382996618ba3490279,
  0xb8288e93ed13261223c35cd689c445793e24481232796383ba449335c8b4e83c8df279bc145d9412649d3c87737c3d7b072366399d1165d9028daf51756e1e0f,
  0x929ac1a564ae3a1089fd6840b351d24da26485aa0489252a3252990fe6589122d461d481081cca7468a64f2c72522449d3786ba8da22055d186b0ad5394a53f2,
  0x271ad7a8188140cd15a8345873717a9d828bd40d4d196c720507111224e94613abd40ca38893e4760a4d4bd20c9393f05a6c6423da27b89132c9f3461e3456b0,
  0x2271740c9ecfc4c9223c9924e89d10e89a0cc94f67f0f0e6458cd3795130e06524534732d636d15197a46d5e0c245a3c30caf8da0d3e197032f53b051
           ]) (by decide +kernel))
          )
         )
         (br 126
          (chk 8 4 2 2 5 16 (p512 [
  0x449f8fa5611d2b32d1f9b89fb348527c7947c14d368a245451e67a46aa8a94284ec0cbb905408c2a56b85ea0d5533ca9688cf3e8912044751ea5302a0a151319,
  0x46991459191e9f5eb444e9a60af4ea046124cc395e918b891274d33260620a30922a51053ca753e26e82a0d5227c83040d7328da66ad3476622f4832aa992a42,
  0x9e6995152881cfe82d7106379099184ca46989626d879050d76985f3ca6491a7ca916254a3c162a9369056790343e46834288334c2d926358d3988be6791f336,
  0x192b1664812273d33ca94ec8cb0962545a62c48152458c0ca90f758cae0a25705594a8b4e5aa519a528c7504f24754114b0369cc4b0832c8724ec2379069ec0d,
  0x27434d1d589022a59f3f162829521b4a92450a
          ]) (by decide +kernel))
          (br 140
           (chk 9 4 2 2 5 18 (p512 [
  0x8c51916815e9910b2bd1de5b116889bc0c812f451e9a83c84458bd45d2b30c8b4793320d1740d03113e9112444095284ad4144d342c814e937184ba8ec1512a5,
  0x8e23c47b1d072365a9031fd0633b5c81d0e6e20c8f0ce34d8f1d10942b0c639961dc834296a9f93c143dd1e828ee22c8f6bc7744e3a1a68323cb690f69c767a2,
  0x5e8b190b5e0a242c5964a1d155546c5e8a1a463a9aa04909ee3dc40a7cb15a8ce8ba872c63a8f2861757a8d9dc30c2de5b5367a95b5cc7a793b8391b10647ac6,
  0x479070b53ec0c9f2f61223a889928923a32c15969d0612051e4d52b4dcc78e89121d2d49c40d6a5e9a68f1ddae42c589169bc7447a873d11e9d2bb211063b91d,
  0xe27e128f6889365c1c54a2e4f93d4748b24c6ba7da224d97231528920e5188320e9f50c8f84867075414fa8da46911164146b91a7c93aa5aebd2428199e22d07,
  0x35c8195268a8ccb15265a4c4ee064853e54a2e0e643aaaa324c6ba7c415a
           ]) (by decide +kernel))
           (br 132
            (chk 9 5 2 2 5 17 (p512 [
  0x7a0b8331c85a0ad30cd476969696182a464f5a663cac485ee638c73361e43cd32d4564c50a9916a93083828f269a7c9107bd2d3748e063dd0f2d4f248a759689,
  0xa637c2d071a45a9871d4798e23a83ad4a193795a1e8330d0211d349cc81102829a6a5245315191b122529027bc1426f87478a52f60f0f4f834a6a85ad45790e8,
  0x9f68af48399e33e0a668c91612c28b1b56a2d5053ca470319ac720a9f16a6493f408c9498b5518cb4f8cb484c945b5cfa9d0cd1ef2b44d063b90f34e0e1bc4cd,
  0x2365727d0b2171148532126c91bc41a64b540889a4448a04699430ff378582ca04754163a8f08b419dc69a62a3093cdc7ba8a34a1e9ba3d4a20e461e4a543e0e,
  0x969861c7f9bc152216acd34c33d9731cd39ba433d0ea4095950e0a69c7467a0e668349cc61334aa34cb50d41b2d95a3c48a5a23a91419dda2a511e4992341d3e,
  0x524e778190323d059084591f030f782a16c79584091e3bc153e19ccf20a699ac4387a66d54938fe87d0ca1a444de5640e0a87a05310b28ea0e5752d474829846,
  0xb8a323c83484e29905d1b5236895e40c2059e2fb441a59e399f54640c90a3d3241cd320e4ae46699f460d2b24c2892696a3a8f83b453eb503d515a61a688ad50,
  0xd10e32306d32e56831070f126c91068289328c6f20c9f6
            ]) (by decide +kernel))
            (br 130
             (br 68
              (chk 7 5 2 2 4 13 (p512 [
  0x793e89a3b511071152885cdd0e8114a4e6b63f8b5818a91022e87749d234cb3443e96908c2a51023c9069f2571d9b86d1276199a8ec0ca914a445213ca7d3acb,
  0x7552174a32d4939b91e4dca089e6f4cb341cd06bd0fe0244f2bb14cba4cb351e9f0819465f9ba361039b94c1dc9a47cf5865463a1bd3ea507728d325a90b23c4,
  0x8f23e1
              ]) (by decide +kernel))
              (chk 9 5 2 2 5 17 (p512 [
  0xdc37a449b98e752994d1de4622c732c46b20450cd72697a2ea0c379de7a9f0ca4093343c42d4da5c6d374186f4ac47e0687ca5370765265685a6f1b47c75a2a5,
  0x87ca46ba4e8f40823cfeadcdc7ba669eca58640cd711c2159a2067b2923d6242d4d4ad130d72fb2e58cdc6bc84478da0c4b616659163b881418911d477028831,
  0xa3a564d52ba68d696996459bc42d21534da1fc6b9694d076431642f1acdec311642ac45199689a4e1b4594b4a928d86771330fecd43e5217c87a672911e6e206,
  0xc74c3307210f2a7c9d3e0a3af6c24ec8445a06810f245b0d1d10e408cb3bac42c6162c53a4097a9f6b90349cd72c2bd1336b4db4d24f2d0d794a6e65a4eb51ae,
  0xf484da1ac37c1d030cb81c8d3e1b5164fc6f49d9e16b0327c6f40b5cfa9d0d3589021631d27a418ef278185498ea490394ac5619595b30d0320f279093329e3b,
  0x8cda67c6c4fa3a4764667cddaebd090c1c9f69a064999e33d072d267d943b99f634581fcb2cca22ae95267cad032568190388c8c8196a811864399b2111f1273,
  0x49913f07116cf19a4f8a31b49f41b44e22a4d144c8fb5c9f93e8fa668ecdc41c6e46b520e4f9464de4611e919b50720e9f28d2227c195324fc1ccf09127c4fc,
  0x51a452b6892b13224c99589f51d6592d32a0e72b6b9f53f230cf5488b1164a60e69a069f6b8a903ccb4a983b34d719d8388527c6d6ba260eaa928d0e836888f2,
  0x1dc993c95b0da43d54549328f41c1c588af4a60e40c40d1b27d624ca0c948992bc22a7cda799fb5c4c9522a49941854a64118c73c8de9f3eb2c2c6b13e8b1152,
  0x37a6483106a91862a4a63f8b1
              ]) (by decide +kernel))
             )
             (chk 9 6 3 3 5 15 (p512 [
  0x508f66841b366f0f68af430c6924ca0a569d15e52986187458ba2c23c9961c0c6184f899eea92a644d5295c756a47ca925a0a70b27d7a2565ead63aa530da289,
  0x458ea0c9b9027768a941cd9a35a264089f479231a69699234cc9a98b50c6c28f1924cd2d9e8a590cdc4595e813e89ea649ea4228d06a51ae5289f23c9329506b,
  0x81a5755152b52469bb5d0f8e86511d5d59932b0695858d526d27b1d17c9f698d345ad41972e2288b1528f08e7325696a056a23c9f8b6c3c51b4c87370caaaa47,
  0x688d12bd13132d70fa9f1966b8cb106d127e66196d781d14515ae32ccd47667372069d91ad423d215484122ca98b8a98188f22e5622c3096154a3c40e46816b8,
  0xccf4e91749840ec295b3c4dd9e948e6a31b445861cb60e69a7dae20f1d4b44f9b433ce6409f44f9a68f38835d3e54a3c22c873345f5191e11e6d33d2635d3e83,
  0x6d41c47a528307723d322829f26506d126e478a924d0748cfac90da678818fe45c1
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
private theorem m0_sub_10 : ClosedState 218 (0x2001000080000000000000000000000, 0x2000000000000000004040115ffe000020020000000000000000000) :=
  (br 137
   (br 86
    (br 90
     (chk 7 3 2 1 5 12 (p512 [
  0xa2c23e9a32da086595355464d18e90734519858513fcab0d69746a2c558cf6898b1b2224692b4b88d25d5633e36234b0c44838d74b68246c8483b4468c2d1709,
  0x7b9a434a4c9a9eec54744b84bd151d46cb4939619a80d46555112469f4d723e5a4dc8f25b1935cd18eaa445e7a1af3f9698
     ]) (by decide +kernel))
     (br 69
      (chk 9 5 3 3 4 16 (p512 [
  0x2344bb3f83526a68a9cc723e62a0c8f5589722498c647f5482358b190573fa32d148452a0e08f3f8798cb14b9a089746af4a394a4b8c748497a089746aae130f,
  0xee4ea6e05d679f9bcff1ee1a2fd379ff1f3588cbf4f7424d1418a514aab47868a832d23c96c648cc260e97079324da1a2654b91d2354a4c44f2ef0e5a4d14c63,
  0x5ca5a4394a29e7bcd703099f8cd2943fa9c4fc2f21dfa90a12d10bd7ba4284ae646ab27e444fd44a864247ba2efd1271d2c87babcfa23ad145c91c463e45cb91,
  0x9531b8c83ec5d9283236968c73ddfa1ef5f848b923ed72ed1218f312448e88db451798c448591e46c254a20c8bb5cb93447f94a8da9e35d4f45d129692d7bc44,
  0x9969ee90a96224a5353f61223b3d4d48b98a344bb4d55d52cb51b1355058b09152488d752bf63264a345e98a7e883d3cff18a7ea5684bdc38a4254abc52a5a44,
  0x27e612c46ba5a2262e35c429ae899f862d04b191c443366a9688f1be7e91c24a0aa2544a632d4a0a6fd15ea78433fc1c6592
      ]) (by decide +kernel))
      (br 84
       (chk 7 3 2 2 4 13 (p512 [
  0x3ce645cfe9306b48da250aecca1acc90d63e8c268a5c48da28ba4c68aec1f4d6439aea13a89ba5c6d11a1b52332ae4894188d29c67992932ec344da44a0d0afd,
  0x3251935d351ee113214651a8dc7439a0ecd24264931345359692d5e937262aacb5193de3a972224c891dd51a6491146442cd68d284c90a125c8d2
       ]) (by decide +kernel))
       (br 139
        (chk 8 5 3 3 4 14 (p512 [
  0xd468d10d1b1a16fd50aec3c9ee968ff23d8e42c68a9485848cb27e4d5118f93f9bb45fa445412628fcb4fd2164248f20c939aae488c1d7a2e45c9a33f5a63a97,
  0x3885d2c73222446467e8af9fc9d7a49c1b50e84b14629929bcac9fa0e2e507398566b63a0c52893245a2639070250445287caf96b1423cab629a252c251d1a2f,
  0x9b8cd32e1210a66cf5434c6233f638bd131689fcf714791d3c8f0d61fa49485113f9ef3f93aac9f8e6285ee1ee73216af11a7ba44245567f5ea4c7e8e63f4739,
  0x7ea8448cd17e868bf51a64a1c7729c88972918a134498c449696984d3ca599a314cb
        ]) (by decide +kernel))
        (br 144
         (chk 6 3 1 1 4 10 (p512 [
  0xd34526ac9233453535e5abd2ae2f6aa47883af59231d6718e5da7b1d18e8d3249b8c796af646344d72945e91f68865b44bda09095065b3f05935e7e3fc8d5711,
  0x5ccd483a949ab44639ee6ba4642c8
         ]) (by decide +kernel))
         (br 149
          (chk 8 4 2 1 4 11 (p512 [
  0x7a58a71fcc7424d118a244ff3f0fd4266ea58daac1f68284891b1efd4251d68868bf47ba6a8e94e931f57a344fd4c55b424c18af88d746297b270cf68a5e5b19,
  0x8cc94b923468af11b579eec91fc3999285a5d26bd1ee938bbaf6be7f8993443f98f273dc53ce6688ef0927ea3aa251d4f639ff112826889356468cb622346129,
  0x3fa5c85a6e7306d6291d316227e9728308ecfdfa4d51127f379189bbf47ea5d1148e5ad115e838d14
          ]) (by decide +kernel))
          (br 140
           (chk 7 3 2 1 4 11 (p512 [
  0x7ab623497689af5315388d757b2d18a5386b18abb3e8c7d25263f4f731c54e5ad188c742f5a2344938d8d1968a0cc4d11d4c94b49348c8792667a5a91af61335,
  0x839923de23535c54917a285a2424c518a2c51168a0cfa2f463da27749bf415f62c45a284aba212a
           ]) (by decide +kernel))
           (chk 9 4 3 2 5 18 (p512 [
  0x15081a48d9a8793a8794ed2d9bb4432ae52e31c9fcb4f7132a09fe56576498938d9ee264bd29c63b465aab0c79197a498fa4fd5b5045954b315565a7ba5e231d,
  0xaac460e7ea5d7b2d13721cd118e6b418d10792f66268d6468a4c9f98f2d11f68a4556262d10e6b9262659a30f5248d9124894aab468bb32c5790e7d12d988dad,
  0xfd3e91114ab291a05eab8891194b14a494954d5745246133237e99a88cd43fa623e9358489a995fa9768883a0cc72128dc3c388d72324623d4a7f9226baac888,
  0xcd5235141f61e91a8ad118e91c458b2916225e221764bc25fa5049a90b4f53248e53092124cc44559312be128d62866c244b8f784cfd4983838b1450a1e4b98a,
  0xe43ccd63887a7aab5e8c764a4743848bd23646d4a849964bb4468d3c5c9ae6158e4fc5e9fa9746da2a1d0420d5e7b92e63b26233527a9b9928d935346121b487,
  0x135c10b32cc4bd35da265d66821239f9ee8db4526344c917a932354e3245ea44713446897a34468af41e4f63691d6433c55992859413250bb5cc51b48d7a9321,
  0xba26446e6ed1668c99ec449f9414f66309559412f649cf763943314639767ba7a62b447eaf67f11147aec26474509719e98c3ca10f728ab32368856d0b98a92d,
  0x87a966264d245284ca130f3266214a93c266e2629fbf64631452c249f89ba46c555c45a2325412a664cc414aaba9c45235ecf4126896298e28e8598f4109768a,
  0x68c44bb9a3232842c6bb0f2bab28ca4295d4458a48c2ca26aac8d3a90b115d5a22bc91344d707f2be7e935ed043164e112c51a28d11a15b196c685d057155af4,
  0x2f4
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
    (br 80
     (br 84
      (chk 7 3 2 2 4 11 (p512 [
  0xa554d1414b94d50a0ca4d51d42a3662102650a331262409f482a7456e0a85448911f51d4143ea6248b2c28ae49889fcdcde3fa141fcaf65a764630d172e52efd,
  0x452651b3c2ea723465a19caf4b64f2310a33d733f1a231e1e5c8b94b64f070fa7f8738d87f30cff46596b5057ce57232e1e8ea368392b46e329d0ea828d72e53,
  0x4ad962
      ]) (by decide +kernel))
      (br 139
       (chk 7 3 2 2 5 13 (p512 [
  0xb23a9948c91a7e0644cc8d0b4b5379aa349a843c8d1a8507fc8d3742ac5a21723289ea92cb35d4a4ecd4c5123628c54d54abb14a970c59191d528cb4ba1502fd,
  0x85962d125252846cf4418e24f48d4ca3327122bb63b14579322169b9372ae7e91b2c5db154a59535232b9468b91d4c54e844cfc65a5c65a946598b23428b
       ]) (by decide +kernel))
       (br 144
        (chk 0 5 3 3 0 0 0x0 (by decide +kernel))
        (br 104
         (chk 9 5 3 3 5 21 (p512 [
  0x1d32a0cdc67899a4ca61e25a30915378d8c12ba33e5aa54b84ca2482ec4811028c9772d1fe3fa4c113491831982889304354b66a17c9b9829fc147549a35fb1d,
  0x488518a0850546c266a3f65b19256b3a1e1aeb142d02505674ad0f949fe2b2d7296363e92d42c8596196a0458c6e12b525226e94a34a54c8636084521c9fbfc4,
  0x9728621cfa46a160b2910a4baea629232a248b1493adaa50b2c9cfd9b9567fa34545825254b1b82853d2325ccf9b923a4c142a6fd42ac45251b82a967a33d1b9,
  0x276b29863e91b052c61230424f0b5291b0525cfd9acb49e8ea4690f24ca34b4588c14698446a6e8590b1828d30d2c62ace33e16bb0b69d4c3ae88d30e6b27162,
  0x327e3f6479b3384fc9151a3526accdc30e0ab2aa698a967b3505fef261b1c3ed044df1e638c248d8a184915292f4926ea792e42e832b246af927a095662cfe0a,
  0x3e120519b90afd2947ec14425317ec8f626712382d0c4c4ca28e0a628813f61293468872464392624d3f2369fbfccb82a345760a91a62c52469f8849fac125d2,
  0x3f9bac71b8289595957e7e4b99f0584820ea28491b57d3f2132b469870552cf498a1216b98a64ce4095b06548e62fd294c514f090c148e62488fd5b4618293f4,
  0x26c513f2350a62ce4b6ac4858159bfb133f33e6f6d2bab2d864e3163e2a2b1db637052950916d9f98a30491a4e46d4458647494ac91a564dea2accfc62ab64ad,
  0x1
         ]) (by decide +kernel))
         (chk 8 4 2 2 8 15 (p512 [
  0xd9bc4c8c184cd42ba1683ca51962cb496a3632c24a7485294fa2945d2342965acb4c90f618af26ecba9e7d052d3cfa49ae4408ba2fb1418c958c69240a65fb1d,
  0x22a0933094159611a23446a4e0a529fb095c8acc1587352824266a1568d212a484e47a573d82a320aaa091b0514aa093256452b2e4e5dc2493a120fecb18ce65,
  0x560b12347f4cc150927b3191883a462ca9295c16524144154a2c53b098cb2c1c5221824ca368229ebdd7656234a51c4999393a5050b29e9ecfd5b48e0a29eb69,
  0xac9fa3046094a4dcce49a4705095b068252d6449cda5dca612424ae90b439fe52bf49ea628d4cb14235fa109a0bf45049983c164e3f483c148294f9c93f9ecde,
  0x214256572bc60a32304b35d4e87d232ae8d72721491982734690b52c14
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 75
      (br 71
       (chk 7 5 3 3 4 9 (p512 [
  0x4da488a96324660a8b17a3f51149d4a14a61a2c52c261e1bd0921287a2c848a5458a50dc6135a0cadb0e0a45d111435e903090bd8b916a50d63788b54c1556b9,
  0x4e94a82b1ca909d63a4223b172d553190ae398851fab8cf51216a5
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 16 (p512 [
  0x959e8f95217acf8c884bf61e33d1f3fc87a3e37829ac7b88510b0f23e4761f377e8af848fd485096685894afd4243061e84cdc7182a2c6790915ea982c2d7283,
  0xf399fea51217f85ebd12b4d6f243a86b394518d671fe5a9c4871bc14d651cf70fa398862b8fc359ee90bfd1643c88a12c75ed3f18c63a7f050cf3ea632b1a22,
  0x45c14d62bd192728eab69490b93c150983ae46390987a5a18e863f53f31cfa50e0a334733fc2f48431e7e3ddfe679f6561d4fd4d5090cf43ce6b52127ea1433d,
  0x4b12961e57c3dd0b529447e9f4df092964393f8790f47d3f9393f43c67a7ec719ebd848512a48d0f24ed050937863b2ca0a3aa33e8d116254c3d2b2f4c71bd1f,
  0xaab037a3acd33e4652a32f70854d59a36c9c558852f42f91885438379ff234662e4fd5752d191a30f0469953d52a2e689bd162a451b4423647173ebf424d9e27,
  0x58cb2c3288ba328124531232c3156d18e89ec7d5522e899a8556469aa326511d33c4d32a9622334852961251cab0af93a1e45aa43eb1c87c7e0a33c6690a52a3,
  0x8b91632cd53a2750a897e8878fe428cf43cc73792712b5ab3d0f2ad1223ab52ac87a64e243d71294fd8fb460a15e87cb44598f0516a41482b0c9154a4263a24a,
  0x650de3fd7c91c7d9a6192d0e696ad49929450e5b1d19b313e93d1a31d47d554488b34426445a26622a6814a5a2cd2961227487b1c4dcc746b440f746b4552488,
  0x7f95f3fc7f946930c751cec4fe0a194a6498c74a5461ff3f19d095aaecbe415292d43f99e4fd8e1cccaa324e9f9fe933590f294ff18e279fe269ad167d04f4ac,
  0xab35a3e475feb50ab4399a1ac48aad2d21cbefd0638f87ebfc46a1cd659c6b3fe0f0510717d6a17d02638439ad57091262d576
       ]) (by decide +kernel))
      )
      (br 92
       (br 85
        (chk 8 5 3 3 4 14 (p512 [
  0x1a349328290a2c7ed4e1e0ea85a2cf747885334c511287a46bd504cb860912931ad1aa3aca17b2785955a0cd45e983059f89a9acf718262a3437c2c45a3d4b09,
  0x4ea791bf487a3e579461a291a16bd1d5161528b0ba22d1a51a4e85b4454c454a46d0b11639a358305246314cd2f49a99b318b8bd90889114458cda0c8d0b378a,
  0x278dea39f89ab464e345775951d8d92b2b660c5c2bef78ba9cd18c85494e8b112d1878bd1dc316cb1723a46b44b2a3aaa826a3ed15567252e633522e2f61e43e,
  0x14b628cd45cf48f91d91af49faa49fa6e504a71b49ba963a4fd9b210d73446ba6f1d2957a22d8a504d166c6c5041cd7a62cc4a53066b270d159cff10b
        ]) (by decide +kernel))
        (chk 9 5 2 2 4 17 (p512 [
  0x345291b0514b1d53b4420d4a448852346f82a32a927241439529264eb152123e41449474f2415091fa389e4849fa36a34a61fa79235078c95d29cd134af5170f,
  0x3a5ea945ea72af0d6296363995e113352f50548c61a95faa941907274af2f44695e58c24a71ee41aa5264148290a398c34151a848dea520aaf20a9d14347e0a2,
  0x49abc0d23694afd3051b1f2127e8668c535bdc31d4a57952fd0cf094691941d1f829bd172306f3f5524890914a849cd1e0ad530a5a34d6873068f6185e9dc3ba,
  0xdf0547d461cca3938af08724d8f05658ff121548fd7ba0ca313f1bcf7518e66b15ec9b2e5627a4d49d1b4a53051a4151941bf41dc91a39ee46883a350554905,
  0x7cdd1a294de41b1c60860c6d0b41996af25629ca58d99c41cde2bd1f31d06a314634453a4cc3469062bca333d079f90b30d4aa993c148b9172a454a2e8d4186f,
  0x46931d4d44e9a23fcd16095b51c9d5289d67c6c5299e3448f5556551ccf8daa4b0a7a5793da4844b35812aaa98dc7e7e106a524c4e94abd0cf4e94a1f4c327e6,
  0x8b20dfeafa941e58ec10a9528a560c7c19d4e4eb3e363fcc147c893022c4ff4191d37c6d0951851e128db3d0757889344c110bb0a6ea49495568a33cc79ec243,
  0x369388944531304306225ed5423d86398a9418409bd16a51110163552a15fa2f452bf6122f46397b094851d9aa344187fa2cc3528ff60865aaf3784a0e2a4d70,
  0x89182204c728e22c54a4b11d50926229caf7e9378e946bd23649e6e9095b41e9e47445a6e43bf5fe6788b2a51ea517a0babd84a3b350a5b1e3a94a
        ]) (by decide +kernel))
       )
       (br 132
        (br 83
         (chk 7 3 2 2 5 12 (p512 [
  0x4af47e97a8514a2b9565ea35a2839dc4b4814140fac491a0e2ba35a259452a4683b148d5e8a18f2812ac295568b93ac513acb3f9ae41c572947ba42cb35d1e8b,
  0x12ab5288db14244a582a05171315dcfe87aac40bf51ad109329e8790f98b149599e2d50568a24e6184d141cbb5291a15c294968f2631b0fe49b5cfabd0b11123,
  0x5aa24d70fd429652ec593156a21c9358862a0a7320a811
         ]) (by decide +kernel))
         (br 71
          (chk 7 3 2 2 4 14 (p512 [
  0x7a0d1b112ab6baf4638af6b8a58ca0e811565a93a2d60e43cab528a0a64a542c7910b6b92252aac6bc151218a42af4b127462c1c65a963231464a7465a94fa8b,
  0x83a64af4650529444a0acb11a8d88348864c1c894143ca4c834c8734e86952844a6252abd562bc5
          ]) (by decide +kernel))
          (br 85
           (chk 8 4 3 2 5 17 (p512 [
  0x6b1193a94529fa48c3da223296a468daf44c9fa18aa393cfc3155e6f6b8d10a5639a2fd093264a593b159625b0b2341ac154664e3161ebd8289fb5c7732d0a89,
  0xc9c4234a52ee7e878af15e7ec4499294bb15e732f899111469264cc9d061244c53fa08c2fd13120d5e9194b115e955458c511a7f1bc2ea88a358a7ea1c91085a,
  0x7e98a3b98252a530f468528568d21c21e7a4fdae236868332d0220b1929522d10a7c8c6d304919828d63881073628447023b97e7e3046d4a61e8d245a21a3058,
  0x4c839a14a55e8c142ca3264a515e4293252c4516830da3592d11487a2d4a10f3f1819fa4e7f24652a5631c82e067e4c4c522e1d18e593fa0c5dcfe35cc19f9dc,
  0x46ccd14a9fa347343c39a4c0c217b0511469264ea1c919ae52af44fd1750cc22293d
           ]) (by decide +kernel))
           (chk 9 4 2 2 6 20 (p512 [
  0x52165a902d109a9e93d50d0243e3617a7362a950646c41a650712341a1e35b1c33c7f414e663b441a888b158ea52465ea74919064454a5e81fd466b6ba051a89,
  0x9a49b446bc65026285e9a28ccd4c58d835d165ecb4c54e8b5186a50de1e46f24dae68af60a196c72f445a0ad18788da649328c82a3249a044ca2e21e992457ac,
  0x42b45224f55714f85a572722cf72870f20a7d093a350f8297a6692243d168110f9ba431b12b54c45c3cf739b154a831ae6894616542e972da294535cbd17a519,
  0x96d146cd743848d0733da27346d0a262918e248d7a8b87f45b15322044ac534658ec541c7b93141cfed14987d0c72991617d4649d5ec541c4d632948374ee0a,
  0xb68839b456257a4c234bd10e45cb5a2a511662a756a7d0fa629ae4c5232f48b19e2f87ba525e9ac8b918fd1f4b18c8679f53f3360ad111b22da2d714568c1d1a,
  0x1c147ea3211663b155e588d14ec3597ccf82a4c6b8a65d8c5304d72054658a448d98e609ae992c2889114158a7ea951a02ee5a66a34e6d122c165a28108d2050,
  0xaf659ae6d3051615e45b14688d158858b459e13ac5344da3154b0502959635b1d8a909a30f3c827f0563b14d119ea0a8cd7378629af2d3f42f58b191ae31cd79,
  0x4c9913a4994f3994abd03799661c154a3c86f519dc4684155342cf241d0f4ad1ac70918e65f1bd0746b44c9628cb8c9052368bb14995a9c411b62af4c7499960,
  0x4a51b232c710546a1e1bd0e0e68d68a95170c72d4d2648f29d0be0f2c74ea
           ]) (by decide +kernel))
          )
         )
        )
        (br 140
         (br 126
          (chk 8 3 2 2 5 16 (p512 [
  0x14d755891b2ca34691142a24629f4558c535cd642a9e2e9d18e18ac72a222ca762af66229ccb6792b8b8c30c545e6e43a0ccb14e618a96ba348b8c545aad4a8f,
  0x74b18b927116c531ca9089bc9ee9bb2e564b4d72466bc5d7a31468d8a6bc5d4ea50d7a09863e996182d732c3258b4f18ac30d754a9e560ab629ac56d8a6b860b,
  0xab22d062a4c53e8cb314ab20a5f539114acbd10e6598a9bbfc62c3e621969128c8b1f4a744893af4a96ba140f2469ac7d225166195b18aab0d765a34359966bc,
  0xb060a1dc831b420dfe87aacb13a8ff0faaf1468db3c20d3968cc5ae554cf35d31658bd19f4515245a565ec154e14ebd45c2bca745d52cb44a3465922628b12a4,
  0x2ac579171708b48e2e3ea8c8e9463fd65224c18ba448b9a2628c115c35e2e53a25265187fa24ab34462a8d2233d52bd0d63e9528e97a4ad6724e8db3c55
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 18 (p512 [
  0x467a4ea344dda2b15287d32c6393732ebe2526ba79562365da9c61a94a08deabb3b4468996344c560977528c7346cb2b14a67a562a267ae92b294c765aa64f05,
  0x83171468ecaca094e98cd46391b51a4e8362835d56731f420e8d96a3a67a8ca520e7f923295ee8b68af45799e1acd7095a8d793e9aecf6888d2258a314d71a23,
  0x5a34453d5f256afa2da2c58d9174ac68a2eb593a945596a1166f23ca594b4e66a31c9ace43d96a4f1762a74c392758d0b46e5a8e91b49cadcb4312a9aa28d96a,
  0x5a84186f2bcf720d02c535c9a8d75a91e41aa457d4540a524e57928a9b9175f33d46d122e7f912478c53463ac70adaa6814e48b8b91731d9655dae1acc768aae,
  0xe2e6ba0e22eaf57d2341cd17b95f2be368b02368b2d6291b0fa4ad9e83cb4a99771d688c7ab683cb55220e54a8caf1a283bdd1b45ad46388bcd523247394758a,
  0x17683a4649b44215a2833244ac932ee2eaf08d2824b4d2818b8ff4c52368aac45d1d4ad230d74acfe37d7d1a134418d68d638c6a30c152
          ]) (by decide +kernel))
         )
         (br 152
          (chk 9 3 2 2 5 15 (p512 [
  0x56a09a32d5ea9d5643c638bd31ca99a8bd0bb10653a1dfeb1a6e63cd51a5749ea3e5e99b3551556d1068b1cab316ba152d15066acb0f7514bd314cb7fcae46fd,
  0x1d62c3c225fe8ea223044f5fe8918266cd44fd1aa399b4568826b446d5493f27f0b0d1c0ab2b393f54d1d7b41045af6828f0896898acb12b62a6a43c69235412,
  0x8321419d1a66cd532588a52244f682c50accd506d163863a6a1a5a28d54865214a719549cf2c55e811a2f9466ad1028a25a263b14628875148d68cb4235121a3,
  0xc224933f68a82c53fc46a1658d37179febd1415e99a8f9685eb152d0c796a6e7fa3ed15763a08b46932d128246af457e367bc754e24eafa3ad122ec565aac468,
  0xd15370cb8baba6babc62c7c9ea6a4b45055b42e5a47c6d8db157a66b2418793cdda218a68d046b85e9058ab28a094ad166c9cf79a8abd04638d647bde7a29449,
  0x58
          ]) (by decide +kernel))
          (br 158
           (br 126
            (chk 8 7 4 4 5 17 (p512 [
  0x8a8323132489ae66cd556d114531c63a1d376889fa4e42b5ca9a46adb14c764888d04222c535e8232cc746a244898266888d058aa2b44ada7e52e5a9cd4d5717,
  0x28369830523f350d63ea346291aa7878c125631d764988d47c7745a6417ca71ad1aa3919051056650aa8a572328a55e3e41cfd621fe43a2456d3f82a34cd11f8,
  0x7d294a08991ad5650493a832d3c91141506c5112378c15194e6043fd3f3068a488da9924ca74693f4
            ]) (by decide +kernel))
            (chk 9 4 2 2 6 17 (p512 [
  0xc54a1326d236a517b4d637112868fa6e8dd467ed12ee83a7e595416284fe1f1d15c7fb0da2894588ea0511504879620fb2743e4614f0f11b2718eab52b459705,
  0x9311d67a8cc7a58e64fd1b55d5f9696557e4ed1959232949fc1c2749328cd6388911f5064751ec718646aba9584c8a260a870f9191b6250f26ec34748da5a88a,
  0x565650af1168aae7e5854923e9fc6c6897a48c9c3fd4a488913157a3458f8918e5ec62b1da26bd048d8ae63b0e6a2bc7f2e288907a087d18252a658ec51fe9f8,
  0xc2ea3aab52b45072f625ac79195134468a34c352b16922456507d35d3cb530cd718e51e3646c35a36c5176c4c7e9252d2347c8dcdc639fe87a8b446388dc7547,
  0x163c8d96ab1412353248ca53e86794b2d30452b0c156c158e4e87d051115623455a958ebdd45a246c56ccfa88a724cb556e362466399e8d2d65a236a343c9bb0,
  0xee55cf7c298e45a362e15d7a304ffa0cb58a45c6088ecfd4f8dcdcad8d70ae499f8aba7ec527ec7a7cb4b1a3660d043367e4fcd75065a8fc8da222ec5474d112,
  0x4340cb4bd9ae668c133d4e4b5372565ea5aa3528c14fd171b2f26294e7f9235887d31636935ab4422d1b5e8c947ca5ab74111aa0a7f2313763ab71b08127e579,
  0x76958c920d160fa5793ac95e98e474968afa0af496c5dae4b424c61cb4f75aa2cc765a2431cbd4de7e4fe9e8f852d46459cc7f92352a5251bdc35cc551979315,
  0xf717396a6ab50369c56a648a57ba2c7b88b20e91cb5928daf453e2e959eec71
            ]) (by decide +kernel))
           )
           (br 98
            (br 94
             (chk 8 3 2 2 4 13 (p512 [
  0x49b9412db3f4ac3f94e42d4a34523373fe0b0713fa295654444923417ea6a2460a25a9cc14f7081345fa35d1f3de22ab1067fc3e3a4b5394dc545fe9ba369323,
  0xbd3a1f5452741055eab344368d7246962bc9154e722bcc993bf445941578993e9224ec167e8922254c88c5cd11fb3f5de5a0c268aff1d828b8cb4d5c14d187a9,
  0x11a8b1f45052da786f95bf4a78fb1111ad125a1bcd1559533fd1b28235e5aab8887fc6d1f8288d54e1e1
             ]) (by decide +kernel))
             (chk 9 7 4 4 5 17 (p512 [
  0x5fa795e8d55b1e4e25a1b5173f48c9694a0a335caf1fe5195fab4494a255767e4744194f3708349d1253cb5821a2ae9a585918af1af3f4aca52152345aadfb17,
  0xc120a714dd168311a8e8655c4d14fe5b4991b1c5b4b53266a918bb5e4c95b49489b98e688c722eca8d56468b36f2124d1b6aae5a4d496af2d15b413f9693a690,
  0xa508f63c9d4de3a2965a5064e22468cb5279cbf61e2649fa6a5f1968d43c2ada245896ace95d3e22710610df1d0be8d829f4518449831d13236c144395f11558,
  0x51d10e52bf44394b059fcdc5291214a0aa17119f9fa3047ea95322944454158cbb9fab6893793f45cb5563050719a60a646091b57a445e60e36a74ad97623d1a,
  0x6298ff27378cb0a5689163f9ac2f8712664e3454a7d0fa4ca3d1a10e3f95ec141895c747ba4e578ff32c3f8de6b20e7f1113a609164c94b0508952a3a2fa66cd,
  0x1c7d4659d0f0ee4e26aa9c9c52bfd1f88ca4609465794a3447d0be47cfc506f307a584c93b7f28e6e505290c1a0cde4e26ea526e1ae7e5788b3893741d1f2d14,
  0xb902919377e93f23f494ec60a0f51828811ac529ae57d4f2485f1111643bf55628cab0c66b8fa88b042ac8d82a96372d0ab32f6d11b491873587949334bb8d86,
  0x464fca4a82a8bfe562236d5754993aac4dd1f1e5124dcb51572326f6d88d14b6a3a08b44aac6d7ece48da82858a348c60a4460a951a4157d0d6cd47623350a79,
  0x12b085cfe4e49ca795cde0b412827f8b2cdc4194efd87a231d0ada7ebac16824153b4de3b1b1061831d7e9494763652541446
             ]) (by decide +kernel))
            )
            (br 85
             (chk 8 5 3 3 5 16 (p512 [
  0x49973f044d8ca382a964e17b359087755ca0922c120aa51ae5288d3f49144cfe371f26e96a6aa084c8a5359dc8b8faf220c7723e8b448c121ccd12266c7dfb0f,
  0xae8d1af417fc141128b28e7e37889065257057f90e26a34cd1fe9fc8cd6fd11633463a9490c74c7c14fe7fd0c9f8872648b07728d1a8917aa77e865244608a34,
  0xcab6c74519aebd14a5152366c9c1af414de6a5063b1b17a31d4a5a824cfdaf2d14a9190b59541b3a6e087a0acaa2a22294d727112346a32fb5e7e4ac948a5359,
  0x4dc6d48c2955d33452e14
             ]) (by decide +kernel))
             (br 135
              (chk 7 5 3 3 4 14 (p512 [
  0xd546873f0cb8fa86547362953f618c12a4cf18248a9e833504ca3653a35fe639370ee9917a42a9c4690a52533514e63e10e44a348317648cc1418ee993ebf521,
  0xf51f50e5a50d3badd444598e2a59f410fa9689963a5213253ca4c7918a767854b3d07488b525aa9474b491a99449470f55b25a7fd0cb891d1dcc31f52d248d92,
  0x1470f4a3a771f08b47e521
              ]) (by decide +kernel))
              (chk 9 5 2 2 5 19 (p512 [
  0x559433d760bb32e8a7d63de5052563f5768893f50d8f2d30aadc863a0419aca71f49ac15faff0538fa8d7e85dabb574fcfd96c7c4148d8f91d4b4fd349bd1723,
  0x64994e93a52a4c166a24c832f4a51824ae9eafa3e9f81cd8b3e91fa8d15fa4fcc74a6224accb3354a8d22e41562a091139a5645e52b59694325263cb64223f4,
  0xcd91b2ec5655da09448ea83492bb619bc7c2bb3796d0e7f051965190631c43b17450a6256f7a2ce5fa4fd635960a14faec16522ec24cbb7f9acafa7e7bc7c519,
  0xc6c5a94e31d861dd2b225460fb4b0c69597d07275288b256a92569aa6f1b10649a36505772707d51a6a52495a6a489c5378d89bd05352835193b5d2d16150636,
  0x5d2d0b46d43a78c18fd9c6788db3c85b06832b25a5e92221d5253d1f1065ea8c5ea9c53ad583359395f53c2928b8fd5c26e679f6f2c723a58860c7d4f33e6e41,
  0x789302ca0c7d7fa3e96d6d531b0ceab88d0c695b3c8e33d06a34489bd2cc726f5f18f4f83860d0418d9e2d583290bb60a0e94d14546f2c706b42cbb31cb16783,
  0x4654c74539528d4988311f8da5aa94892d23a618bd51976791948514e428c7469467718e2346b51a0d8233c4c94e8d08b8fcb44196a52cbbad8831ae8fd6d326,
  0xd493a6e4ad574fd1b6b8d7126732046fc58cf57d37129a5a6e4debf615e6872d13935e6e55e5a8dc743e99653843d2c2a43d3f463c751a46d0a7d256835187d1,
  0x1852945291a4994666c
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
    (br 86
     (chk 9 4 2 2 5 18 (p512 [
  0x94740ff69a6e96a32a52a294a6e96a3345459192853f1713e8c99296a2e45d0391cac2e4fa1a68d25ccfa2891d141d45142cc52dac87d5646792f458eb4562fd,
  0x69cfc629a323336229f9e91713134d645592e7bc4443cf79aa3a8d12e9913d344da3b9af03106a90533dd0f2ad4a368a5324d622e81b2d2e1accd85a2d0e294c,
  0x350f294c0c96c5c5292e3fcd73dd175449f9fe6bc45a24d6068d0215734535d1aca98b7714f4cc993146bd64aca6a619892935cc5508b935c45a65a226a95cc4,
  0x1cc8527ecb0b6d14585786b9a88942b2d5222cc5116a52bcb94f8a525c81b2c9a932549a232d2e40c7749d56172cb4fc3c9489bb2d2e2071d55c8c45b259a19f,
  0x46992e55656b118af74f89720c98b345aa6a5ebdd531d14a93a8aa699e324ab6b90713f33d6a64cdcab8cb0f0a2b453d4b99f4166c844793b16d2b09746b2da2,
  0xa878ab41cb97b8a090f48d41a1a62cd1f434c9f94a6291f0a988b558cd3938b52961f5918a52a6a54d3f23e1e25ca5a2cf5a22e46b0d70f32c65a6a9590f93b3,
  0xdc22d56549925ad062e20d0726b0f1a2aba1f234fb345c94a6b98abd27a344c91a2c526abda9822cd19eb151a0af6297266a2c6296c68c6d3ef70c9a2ac4b798,
  0x11687a373d1fe878792d67aa291b12e36a9b3fa094550646067923614c6673f46c35cd1a0a1e64cd5524
     ]) (by decide +kernel))
     (br 98
      (br 150
       (chk 8 5 3 3 4 14 (p512 [
  0x654a91a8c4ca66a7c157a2f51d23b0520a6ba4eab688ab42d274a5319f9713453f3048ec645ea0a7329ab5a0a9ec9e56534bd11752986251618bd6494cf672fd,
  0x6da211b2bec34f4cc46c471988366d06560faa0912d71bc7714a94a7e8351a7c558e6ae88d7f8998e9235744caed27a896127682bd1ee5188b4f4cb28d7649c4,
  0x493b8c622d334fedf370ee3f942224a149c775d8a545927539298ea3c66a7e33656ab24e505123b89191230d85335059a46dee23a93aec47aaea0b34f72b69ac,
  0x35c52a9c3894e0e30729e1e22e47291
       ]) (by decide +kernel))
       (br 145
        (chk 8 3 1 1 4 14 (p512 [
  0x4cd8b8cd9fc455628d051dcaf41d115d88335c5049f9e9fb172a33565ccc558b92f6921cc3b94ed12a2bd46949276cc95f294f820d9a9ec0c53b45fa346230f,
  0x53e8e88293ea722c244811a49fb78eed145dfa88aec419ae324446ab1d10650a7dfa4ed2b2adef3f1a214a8ba9d491fa444fd465729ba0d16465032b30545c5,
  0xab27a544c1ae9a232c8bb193d5763a4d53722d3d4fc0c539a3110cd81a9e68898a73033dcaf8e9033447ba6e40e0a8315e7ba853efd1fe2
        ]) (by decide +kernel))
        (br 139
         (chk 7 5 3 3 5 12 (p512 [
  0x4439ae4754264cfc287396590a27b414e452a828d5588332c459a2f71335153f4e556b9d050e4c59a02320e673d16a7eb366e1fa2357aab1928b0ab99cad4711,
  0x26642a731d2f4949833d11640cd15597a50a8c65811d826723a7f5593d50cdca6b2
         ]) (by decide +kernel))
         (br 94
          (chk 7 4 3 2 5 13 (p512 [
  0x32ec88a928d42c878aba8c7455a6e4ed060a2768b7bcfc4589f42e0a46482c448b2ad06a313d5184ed051982c1c30b1929c4185f6494a2748d214bb55c454731,
  0x6b9fc9127444516f74f453a222ec83232a4a6e68c748c9a28ec2e0a13a9ba17053ca940568
          ]) (by decide +kernel))
          (br 149
           (chk 8 4 2 2 4 15 (p512 [
  0x5d4f1d1a24fa4e9120629b1b4ccafa4899c74f293a9449d57306d69988b40d334fa260a22c41a7cd11a2a71065c93a85a244588335d3e68a9547190894660ac9,
  0xce0640c6f0ad99a61b4975819fa55ebe2e4de892be4cd1d4f69a2068385a96921fe529e53f19a7fd25331129fa4e2951e2954ed155c148e841a7c40d06458ff3,
  0xcd2ac4c89fa374da791b57cb51be660a322c9cc59ff330449169a4ec6e825cd97948cba346f2b7414a5a20d7ababa9f93f61d
           ]) (by decide +kernel))
           (br 79
            (chk 8 4 3 2 4 14 (p512 [
  0x48c96a505192823796aa714141a3e6a20c40d071b2369da3a81a2e0a285faf720e2ec9ea34892d4998cd2966a8341e0a3443e90737c14b5266818fa7ea0e32a3,
  0x1229e0e8f5d93327461a24a7ab62bd332754b3541d963050719640d1e389bc3ea3446a0ea7458cd1cca519a9dc3c59e1665a772717266ccc45a1622e670341c1,
  0x4dc9ea6b0f3f407687a94898d839cdd7343caf85837cdc9ad9c40a6a0919b9bd82a71ff0712214d
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 19 (p512 [
  0x366a89117072664583197d1283d9c559865181330d7f4cd765cd615fe4f3f07722d1a11a87415675393d2cf0533556414b9ab6ab9f9274cc46a9d5b51c4682d1,
  0x5128d3f2255955a6f3314220a55a1e990ee916094907698a733743c5594248a3d12fd10f4de66266abac93143d9a4ccb529c9ec6547118e8244ef5d0ab45ab63,
  0xbf8cd2d6928904d4685291699a354e388ab43c8b305272d451a266f119a94325250d3b4de4e87b041cd565192743cc223a9455b1a892a24f527559499bcfc2ab,
  0xd9a4dca14fd864dd3f43ca51f452a0eaab351a295994fc7d27ec39ec154d9487e8b52ac55cfe6f11a290b18239916518591bca16195b524a34fd2785a942ecab,
  0x3d3b3fe92a50fa3ba4448916a746cf60a3f42ce8d82d3499855a954e3891b4cece30c8f35e7f3d8886194e7ec467214666a7a46c466254d1b16193a762d4fa4d,
  0x50caa44cb6196a8910b3793d8eb05162aaab2aea1aa3191123ba3245b0c2eca37f91d8ca9245a36670507d41c236a59ba668d42cb3a6693cec2854a46e7e1fe5,
  0xf522509354f448a75375393d122509dd3220c40a64a71025a8da53d75820da295323e974f7292b59f93d4fc3b9461f5495a90b2929a9dd336b4489d122244c2a,
  0x8b5654d142c3252a6a66474c32629987b344c94e20cab8c8ab45a8c9cb243
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 92
       (br 94
        (chk 8 4 2 1 7 14 (p512 [
  0x2d3b0590b5ca288b116f749e3a0d169a667bcac8789d29d1a3fd3e51521276826ba2c346430b25620d1685a5c45a6690896243454ec9d4655ba092185a8e0b07,
  0xbf233b94ea326291842a8b1d4d466c6e7a17dfa2168e95e8b2323463a4fa22a50b1cd63681d6c6993a20d9e93d044691ba489da0cfd23828ab334528a54fd3e2,
  0xea771168f25c3591efd11a12b468de6b4b87791c1482a448e88b4760aa520a4168a348fd8c87347a7c3f5052ac309e516a70f24150b4450a408374585f1e4ab0
        ]) (by decide +kernel))
        (br 131
         (chk 8 3 2 2 6 14 (p512 [
  0x5e672b0fa58545468a55093a66c853e28c5192ea506f25c8d5299b6111d5299a28b2bb6aa490a66609ae1f46ba36e24ccd743a2c4b98308d4a50a7cc1cf67f05,
  0xf445b345294e3dc472bd524acff45a3445a7642524a694d1dd1abe99ad112b699964ac8b4bc86663fc4ba94a19523e8e68d11a66ccca087b95e4e9474193865a,
  0x10f4fd2b133a2b34938f743c93a1e4750b3787d4ba9424e970b6563ba1e43d168d68842da243d0b459
         ]) (by decide +kernel))
         (br 102
          (chk 8 6 4 3 4 13 (p512 [
  0x514f3465299c15966b868c162213d9faf711524f705f275966bc0c415fa4151d1a34199aa44a60b2b27a7b9fb17a290543d1d04546a3a4294982a82cb35e6b23,
  0x965ee668b28c27d969f91f5b68a5caaa6a216cb4ba621cc85516221a2971a23acc68223ccb82aac4fd2e2153513e974450513e20e0634a25970f21e2ae0a2c57,
  0x11d106a4d04346b635ca39f935476922674d4fe43571a265a1c90b3c5b5699589fad8a91
          ]) (by decide +kernel))
          (br 142
           (chk 8 3 2 2 5 15 (p512 [
  0x673dbf946d13f45bf26519fb3526e87a6aa9aaa267379fcc459e32aaa472b52c4482a7e9a959116a0c1606414b14f9198b87ea2d351b440cb182a7d172a5ae9d,
  0x27124c14ba95a2304fd29eb4c6440e7e68d2449d9643c9749c878c5a20c4f781a353e11250a34a5232948210ce699751ad154c143290a53c69a8a2b375878b12,
  0xa58ba6b4f1177ba242a4d37bacf2b0ab564d351b5cd12825388d2951650452a2d9606b5553d6091240d3f23c8b4baac93a9c4cd1611687b0652a492740c89519,
  0x14af70
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 21 (p512 [
  0x6c3294e60d6d72063c8e6a545a343b9163786f398c322d969d11a5190f40d33659af2311a55d3b4ac388b62e8d6506768d0fa90a74b693a579072765a5d3f05,
  0x7d3f4af85903224cfa0b2d5211290a2c3e95e4789748d0322481a6afd45b2d3a22c810a781a0c6f0ce26f3343d16cb2921194ed12846b9960d6cb54883818999,
  0xb4452a068b65a36423f44fd564588b3394567a347d0874688d328a53f4cf3e9dc1448946a9c7e8d346a828f0679cc972e8d63786b515034588b11643175864ad,
  0x83bdb616a55041dc8f5594a12ed320cfa14ad1618ab53858b2c8335c439aea745a36061166883ad25331164b91d863450320e167d08e294a72ae9a0ab5fc3ba6,
  0x833d4e8d488610de85a14fa224a4a6622d6285a954151887a6693a9417ca522d1a589ac07195d0c51468fa31a3d2e25d0b30c1f49768942284971f449116fd58,
  0x5cd1304d735a7e7a22469a94972852327547350852c432a35160a5225a639a14c121c528711e51aa0a2d4e11b6991699a1e06b99b064e8d5584683b53a148b47,
  0x7b1710b2362e54b2cd155855a3425d0ab11a245cd19eaea2c6b2548b14fb2e4745246878c335c16f39a22ab25d1ad1123429a24b8d3a79871713181942879a22,
  0x22ea6cf633956ba94548619464b952d14293a4f95928c9758d5429c44a162232c65a2cd18ba5681995948851971719625cb3c5ca942d34ba91765953298c8a32,
  0x30d59819594649ea4648e9eacc5c919eeb4a332bca952146acc0c69cac9e903
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 83
        (br 131
         (chk 6 3 1 1 5 10 0x24ed117621ebb4f8d35296a28b1d3fd21458b13fcb529a93a95339589d1a63fcac439fe8b14a458fe9f6597b05 (by decide +kernel))
         (br 142
          (chk 8 4 2 2 5 15 (p512 [
  0xb9fb2995c141635916743e7a589b48d10e58887cf5272c4da49d1aa53f45da1ebd11a5ea8da24ccd732c52ac4f74f93504368ad49d2f5522ac55b447fb2e5711,
  0x321cbe40cd3a4a95a22ad37524a5206d75e869917031a6939fe9f266939495054d2968a35c9129556d12ea3f916969ee294ca9622e953194f68acb13a6594a7,
  0x25e8a12750334dae42ab2a30a5509a2b114aa6a9222552f70d343c9ec8c91a3236aad9640d4d0a9a8a5b23146cf0be9f1528b28230499d367ab51328187f34d,
  0x35cd11
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 18 (p512 [
  0x9559ae986506573d12249d4a5a92730c9d658d12855d1a3276ba7e0b2d13e529232960a969fa3491923626f1b459191828ba095620d5b48d1b051a246bf5aebd,
  0x9d6588946483368b520c6b1cd3e13e6791b1945b5cfb05135549294f8cd96261889a2c5ca94d59628d4d6885298614b273b88d4586194b6f2a42469b2795b442,
  0x65865c0c41a7dae5b48754a251a30c529871928261cf461a7c22d4181a5627d5f1b436994718c891b2d1b28d42d74e87f9870326e918b1234f752986a1162a08,
  0x8aa37ccc32c1863699b469a06145b44a143842a8ad190d24791a214ab7d44f70a181b2dfe32daf230d61af2b519066999f35c7145b3c4c8b5529fa2923ca94c3,
  0x6588b1368c3514ab2c596584ab6b80c0cc7f688ee2066d3f562116d12ed031355d916cb4fcdc65916871ae6884714245ac49f1428c9634d36c854a1dd0327c68,
  0x593e3594d3062f3d11281a8dae9d0cb224cf7f9ae19f3d5354519e93b2c588b1368ba870da1768227ad1285234fb5d6a6185467ad1236aba763fe7b491164095,
  0x6512850a111a619b67a448ff458589168d30e2e0f34d4d47d2253e34c50ac5193de560fa111cd987174acf243cf5aea50c39e8c38b9521f53e27c55bde561864,
  0x53448cf79a8caff0dac319e3248cbdcb17f986cb112678a6cd465206cf9eb5c067c2ab2d11769f14d95a9281a6a6d21ecf9885f0da58b2ccf9186ba
          ]) (by decide +kernel))
         )
        )
        (br 80
         (chk 9 5 3 3 5 17 (p512 [
  0xaeff428bb4dd230511ef704091ea565ac53e112cb0ca3e92294c14a309130dee2330568a14d75486d12ea910231931549f44090b1710a2533d81a0a54b5d3afd,
  0x2d2317168a447bc745893d3dc6f30cd7408eea5068a35fe8e9ae1864ca047752a162e32c529326ba144d5966b0d761a662928ccac52a066b982ff469291a28d9,
  0xa32c61c6432d8699a14d11a2489ae4c98623c8335cba196a4b44c343a3465b1224e8f61931294f20cb68a350f3d16d57d376b906a30a51b5963b906b1818d73,
  0x56a99b2cc9408ee12ec354a74132c19a9629c8c33fd4d98891c14fa28ca4a5648e33054d63a08760a463b1b4774881fcd79acc5050ff4de0a7d21619c7d82a45,
  0xec326e2bdfe47b2c838ee6ba44bb528304e67fb0c6195e2bc6b43cbb528ff4ae46cb0b63f95e15ec1214bad72429591e49d337fc1c3b9ae9146a7c9ea326b81f,
  0x5843b44777f865b45571d1a228c836b8b152a051b031fe106730fa8cbfd9630d1b23cff0ab4391f3708f1cc7d2e8d6cb46aa4068839cd8623da20f716d0a4b9a,
  0x966bbfc9996232e165dcdc32d338eaac8588f6195632cd7368d73b8cb23c77589854a0aad10ee68b5c28dae9108f32cd768a943b9122ed1e51b0c28ee6879766,
  0x1b4dd1aa326e6b87f2463a0fe1fe4ea50fe5197639a571d35c9146aac67a4632e163444d176824f4238c3417f8cb35cb69824cca63a25d861a30b30cbaac420d,
  0xc3196f743c95976244cb4694a7f21e5d846aeca62951d244b5ad865c9c3baecf78c89132cfe8f1fe25665b0d4a971815651d6b9231af
         ]) (by decide +kernel))
         (br 131
          (chk 8 4 3 2 5 18 (p512 [
  0x98c8a2a672b4fd199e84ad12cb56d3a27cc31865d92e588d3389848e93230cb52961e668712352e5654f2b246a9ec32833bb08bb2a2c34753ba287f7fd251f05,
  0x8799a4e4f8d33f856642a09233349d2eff44834d3f96a675b1c45d8e291a1e69ca4ff21e698e67fa2cee09f65c9c2eccb13badd9c9dd25a290d14938f73e8ef2,
  0x9908e91a1e1ccde9f25635d0256d4994a8c4754130c814a6567f8813fc734f8530a588b2d16973e866aa4c124431a8c4690a992be91a3aa514996a224fa82810,
  0x7bb44a0a3256d6f879ef1d08b1fd3234d2b4b93e4446133c468da7f21c4fd0f32d165fcfea51761ccfe
          ]) (by decide +kernel))
          (br 152
           (chk 8 3 2 2 5 14 (p512 [
  0x6e22b2c51962d75293566aa63a246cd11e23d6251cdc34cd17e99ad71fa3351e7f88f33562cb4f83ebf49ea6a9f45ccd4e9333348e852aad231f59a9eb457b11,
  0x8a3c5899b35d1a2c4a39b996214c314a95a6acb35c2adaea35489f8ee43c529333721e9ba3d563ea46d166851a6a66bf4a54e42247d46ccc659626b90a43c8ca,
  0x819a333448a52174547452952ff14a91a569bca43c9529d3e8d34b45899a531fe8946458b453ecb25a208a923b33448334759a8ca992a4850854ba1eb121ebd6,
  0x3344399b491628e9f43fd625199a18669ac4cd28eb634c8da48264a99bb349ebfd56771461aca34491b2f52b3463227a66b44bd55b5c19ad1294ac91d
           ]) (by decide +kernel))
           (br 101
            (chk 9 4 2 2 5 19 (p512 [
  0xb88d90a2430c7ba347ba166d1a645a671d82a5ad152828c147e9924ba3a8b2d4194c9474857ec5c5a917210a92d48b829c45a844bf4b514a296c70545a3d3b19,
  0x2f054b56a22c61a5c30d2e589528d08954962fd4289740d051224baa4444de8b48442d528b9177e882c74c345a3c45e2253561153115460a3f47ea0a95aa5037,
  0xa9b45618fe8b19a49c6f48cd34868a49d572b045a9499408a92951e9f1ee58bf65ad10a944a7a5881694d204b13463aa98289ecd4b14ac6891e30d52152c32bd,
  0xcfd4397b94a5e3a14d528a521d124f52991c0c449fe66cac43d2e918b1a5d0f47869cae0a554a524647b3487cf63b1109766bf5562944868a534995763a135b4,
  0xf34eb69188b23c8e9911634c8b2a56a4ca463361f1108923d1afd0998290f21e99c1491529373fe469f045a3e228b8cd2957b13f378284794b453597b4151740,
  0xe7b059493726b0f15166866a350b21c9f19a4393e61528c340c9f4b9271c57d6782951a3c96aff5169b05908cf0ba8f1fc0ed1629a31916d34ad1e54512a506,
  0x6727ea225ccfa08c3334a299e8f238cd30dfb0508d52a8a4f471668897ec466a21f3d18355c3ecdcd35288793e7d9186f3dc6199a95a3c714b8cf2924ca9452b,
  0x8213b7fa5699c142ab3b4ce0a2c3339b899b3647451234b89f4accf2260b410ff33d23a2a1e21e95ad4a5669fb3d888d316245ca2c8d0f66c467223c8128a879,
  0x18541458a6d0453d02a54fc15211534d5021ad0f4f92b8296a8ec444b8ff43d7b34d4a30cff4f84488e58a947fb0c529329fa8854d34117452a53727d9a9733e,
  0x15326aa9c5c4893534d0f52a7c4e93316b4128299408c3
            ]) (by decide +kernel))
            (br 107
             (chk 9 4 2 1 5 21 (p512 [
  0x843edbe5a295234dd2d2ac30e3696a267f49828891871b4ac449051a7374c95666b442254aa28892e294d154f469871703ca2c4dda3054487d45cd18ca7dfb3d,
  0x6819e7d8dc0c3ea828ea5a132469871b81861a6a35a7f1b4ed3e446568913f8da7614611c6d6b2ad3f44b442d285528e64dd9e46ca6a467d14a4893e4ca26065,
  0xb69597a68c6d3b93a469f8285290313b4d256cf48cfa2d507054b5621f430cfa369625ea942966e9d14aab09d9f46d5297a4ea7e43192da27e9aaf52b3463a6,
  0xaff030bd3448d7f90285107272563b9fa30545244851167d2929b906a581a8c49d235eaac93abc5050b1c60695a744183595e40e9ac29f54a4ad35283033f512,
  0xb28d129f82bf45e94a146ada9523829fa3f4529169f93793c147ea0a870bd2960b2144aac959032a4ab0cf2957121cfa44a349ba75fa11226e409fa7d224c241,
  0xf94e424a4c12948996844a173793a7c23491a7c8722c15932a3829278e830aff0548cee08b4fa4e528a5a692746c14bac75131110a09ad321c8b4dc66982a308,
  0x4d2921efe9912d545034686b5c487a088140e3a11b2f994afa6e7311a69a4e813e8a53ba8c699122fa6e388fa2347951a44225a6186b6146899b8669ff1b1cc9,
  0x31902891dc30937448ee8b26e8713f4dd163
             ]) (by decide +kernel))
             (br 71
              (chk 8 5 2 2 5 15 (p512 [
  0xd08b21cb19ba963b1117a54866a448e986938ea992a60a4293f2ac3fd76334fe22e7e9927e55a4422e0a55aa51210b05678652c48508d1b556618bb5897d2efd,
  0x3e850b52f60a25d9b5b3889ea9452a7a8d079559764e44baee7e4fe36484a546c6d1fd16cd266528972959a4fd9993af66e4d4938976687faed0eb5097668fab,
  0x4f669fe1fe998daa521d1a2961615248b34bd2d45352d43e922d66ea510e48a263a1032fad4894baac30d4119a9f2569993e4ca360a2177f45d7a4d4cd30c549,
  0x17c14c3369cfd0fa486f2366e22cd314a489ee5f28aadcdc459c5129f1a69e9ee34d4a0e6bb1fd121b469a948e991032c576318d6399a6334d330ce29705f21d,
  0xff42c8e98430b0ca6b4e23ad33f89db4e7e4ed1d08e1ccdec32fa1f4921637a76184ff19517372d243d37378a56991d5d8ff34d1aa91a6
              ]) (by decide +kernel))
              (chk 9 5 3 2 5 18 (p512 [
  0xce4e2392d43c8ca7f3729a96d263a17b1d49c939844785aac859560c265458b66f156bf91b8ca4687882b0ca310b4748d6697a475272f5461b60aab9bc454a77,
  0xac11ff234f92705f82af4cd5184a6aa32a7a016d8236c768654c1491893c163abd1fa6920a877fa349b82fa64bd21e0acd5587f0854649114e928b17c359fe4,
  0xa61cc48dfe5e9226193d4147fcddfa217378899a8b23646c8b60861b4d127f4c8d30cd1766198c6b8d90305187110bb4887e922bb1378297a48c6d1a1867fc15,
  0x8cd94a364ac8119a61ca51bad8cd30ce32d828ff204cd2144b8c35197c439864159a42d25fa7d12233491474289053fd0e3f840dfe4899a6191305a48ec4d469,
  0xa9ea5a69d24befd16a69891d16c20be891b4cf2945d846a94993f8994383aa9516236cd3dd2730d29519290e29f5052f610ea8e9fe3fc90a1f29ad8cf38974b0,
  0x4872360de995d485a291b3fcfe266a2a3755ad97c23640b3487a2891ab69927dfe7111d49d4a4fd0eab036c151daa85ebfcc338c44669fe559a615651d5421ea,
  0xcd3fc1253db090a335214cd1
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
     (br 140
      (br 98
       (chk 9 4 3 2 5 17 (p512 [
  0x1e4f05528172ffa5a06fd35c6b9ff0520a35da2a4a8a2354d9a90940e3ac111d849fa8920a4f93955d03419aea52fe3f97f578c77fbde461823060a969454ea3,
  0x46225bcff10620dfec72ae8498f17175175053f5069f448611bc8b23a938609ce5a244c127dfa8335c45d064b5ae4d4ab5c883adc449b9563c8791bcee419ee3,
  0x5e8bd27dfaf729a32d8e6193f05939473fc46b1e22a52ee579fe819724f90522d0b1645363a5785cc16b66f15e7f13784a7d064742ea064f93b053b8ad973353,
  0xd069f15d849af0b2ce9cceca79292bdfec3828c71fc7d22f0914d2bb437fa6e99c1448aa25094513f317ea0af78e899aad092eab0850d2dfaf74e65a3fc48c24,
  0x939a9dee17a63a8f053f45cafef757c8c98a2e1066930dfa0e68353c40d0b32cc1274a7aecd4bd7b863bdc7fa74d71aea7a7299cdc7f9af4d2126393365857bf,
  0xfc454ec117a8e9825053584864cd460bf5ee88cc44c5414a5097f9ae2929aaaa4d4c127696ff51c4595627c8b2ad0665b1e0a1fc398fa5357216d22ff206184b,
  0x914227caf15e931ae7f9dc2ace648a0c308de2e4914e42e6cb4d5e5062e5af278285ca9b053f45093f1d20a40a45ee1231d0812749122d3e1265c922818ec144,
  0x6597241bdc4894142cf74fc1481c44204bd7b961534fd1fe4fa9ef751d378291b88d6d0
       ]) (by decide +kernel))
       (br 86
        (chk 7 5 3 3 5 13 (p512 [
  0x12844eca491b44c97ebdc24d2d98933425422e4a2cc5232127568899a1667a94b494267b2cd72a27bc8c98a464dda2fd1162baa5556964c5966bc463ab116b21,
  0x13148d4116a33d315351e53c74849fe8dcd4919317eb5c938d79b93acb0ab6b99633d6b2d0bd9a850c7596649722a49
        ]) (by decide +kernel))
        (br 82
         (chk 9 5 2 2 6 17 (p512 [
  0x397b051631d4789bde48ed554e19e58a0ca708bc7535baad4bd9694505d2163a7e93342d3f0510a369fa17542b10cf8ecd48e97258a748e962c4ac27ecb59709,
  0x3a47472344da8f15268d0c49d1a8ea841c8da4cca79888150bf5ee49c57dfea398693a768d28a9da4f4d2ba9d90b2c3dd5f51eba1748ba8cb18e91d2d4bd9a8a,
  0xaf147829ae7eccd624c54d44498ac461a8a2858e514fd4cd3f053c8c3bf4b52dea395e3f54d3c93363c164e16b111a23448f5ab067eac65a11ca7474b922446a,
  0x4be63c151d11a5e8834ce0a63aac33d0649d1731cd723d632d88b44bca9a4e90ba38d79b9472b6a3a3dfa4de663fcc74ccaf50822d4d34e9263c141b47350bf4,
  0xa5ec6c8d91b679fe99a2d1e4cd371fe7ba3699e6ca4d0c234bdb7c854e20cab474c4ac49da9a9f9388b29ad33dd8e137a7a06aea96998588a54730cb78fa33a3,
  0x222cc31125ca7e0aa310b8285c97afd8b952ab13b4fa1661c845ca465088d51cbd53636214a19081fe364b8ceff51c469453fd72f7418b91eed30cf9ba4266e9,
  0x8929e4fb4ca123ab3b06b10b51e539225166983fa368b116579a72942d3e46cd34750b5e94793c1423a895b65a34cc1225fa3b97
         ]) (by decide +kernel))
         (br 90
          (chk 8 3 2 2 4 17 (p512 [
  0x7aaa58c7596514a4a6f1d4d4608ff4de3ad10d18eb2e47090976bcab14e55b5ccab2e3a11291b5e0b1109f519629388b678cf305a21a2cf65829d46d732e232d,
  0xd56d2065e9f481c7512d70ab5e9964f942af065a2d124bb0c468a10a63a29d7a28cfa14781a2d9e2ac20d5539a047d2eaa288f28e3a9ab3c7f91e3ea5da20936,
  0x1436d20c9723c9192e7d24ecb08d216da91841474e2045c0d4693b3cd33e923658cb4789d28cd127d420
          ]) (by decide +kernel))
          (chk 9 5 3 2 5 17 (p512 [
  0x87d2ea5a8323cf70ea3289748cd7828ff90aac408854c4cf1964e4d4658ba8c9099e82a46518a33dc5c8be608e705408831ae54547aac8c51a433142a9da2bd,
  0x622b74122e63bdc7965a250afd25a4dc6529cb9215fa1e50913a53b3c4454e57853c0caf67a2cd3109b2c8cab8293924cb6a12c148cd32ad2d909231f448e0a9,
  0x7f95228c6d5cc8c58972a3a5c46a44498da2deb14ba3c4dcda458b146ca0d1662a72aa48a0a24f0524493bdd2e2c4a7bdc3456294d1662cb146d70b9b2aa2446,
  0x9954e1960de8f4b98212645a7caf6b8cb44c1572205112848b994849865c91742542970a17fa2f234c42049b93e5cc15820f26598b5d3a2a20f51d4514d589b4,
  0xeaf085d355b44b0d969d1493a8588ff24646414f760b450632cee12e54b44d7478a332482992cb449371d4588d7828ca47b4491a6248b2d4232c89196369126b,
  0x9285ae63abc2e471aa91e33c8919e1bd128b19e77182679b45c94f238187d42c9494e69912c114e94c8d3e48ccf2a49f24635ca15c8e70902e59f036b91e8b13,
  0x8c8b084a3b371b542c1103519572368845a36c148ca349d3ed712e918a14cd3b35cde27c67ac4a9a2868ae4d78e87925d8635cc31cd16cb05d2c545549274f8b,
  0x17d4d4745cb3c4f8ea5cb04c314254982a1a44489b428d425c986a717254a3c55a5c2c6121f546619161b48b5381f54248a
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 131
       (br 98
        (chk 8 4 2 1 5 16 (p512 [
  0x9a3b170a518e0a9f659332766f1a28ead4c91a28e91d5097a64c2482ab28bce45ad466e48c4dd465666711516b6344791fc91996f722f330fe1a57a45a8d4f2d,
  0x9a9ea07113de3a1a3334f429cc332e4e459ef41828b0c16722133d41652b529652cf75aa7b45222445fe638c382a8a3251111f0531eda2468ea2299c15092124,
  0x3d8e8a313f87304b293a60c453d1825bd131d1868889f939ff33828519033d64cdc59c7ba854b616129ea0b2309f8b93313f9ba46cd28e220c1aad2d414f4689,
  0xa31c48111aac8cb197412820ceca9985ca8cde64c453d938b9304a713f63bde3a94c14529464ca5252d
        ]) (by decide +kernel))
        (br 86
         (chk 8 3 2 2 4 15 (p512 [
  0xcf44e93d578b931c8dc5a6f238e992090c74a7344cb553342433723e3a0d33fc748f2f52e91a965a27c8b19a2d9263fccdbdb2b1d1ac09cd74595268cb56b11,
  0x157aa08a522cc966cb427a8b0691a729aab444a5a35124268d2468a7d4113e68a863a1a36f143413265ab5085242af35c574ea42927acd945892290a9481a12a,
  0x5e16268dbcf71512a255a290a5554952a3452951a4aaa97918cb1293fa94851fe4ec8c3b92235cdd431d28a242508a13de92c70d349d2152b46de26ed327cb4d,
  0x19e5dccf35e8aaf88b2f50a214358b6429e41ae963090a8d4785c8e67923c9b8a5dbc7dbba4e8d5287552d
         ]) (by decide +kernel))
         (br 92
          (chk 8 3 2 2 6 17 (p512 [
  0x768921252c3ab6a2db5499989751b349da3a2866b91d3eb447fa9e423344f9658ec862234612344a715e6bc8509a28afbfcd72c44fbdc679ee444f732c754b23,
  0x43fcd713ea0abe428b146a75e949292a28ad982ff5151a52cff525455e9273fd45252a5a1db4316c349cb12da8d50e224ea434d1ff3d99c1451e4209745c84f,
  0xadc4493cf4a94e827e1654c844fcc111a3a8e6422db21948a3b4c55a4b44639aeae9fe619457ba2c34e4293a9d4a25c4ba7ca31ee4f95269883379a24f58b51d,
  0x4748ec9cc34e51118630f0657c853e60c90a4e6f0f7bf927a5b4490b0c57d15521ee90896d35386792e61d14c12762f29eb167d50d0ba2bdcd74585393eaec84,
  0x1468894b485270a1678cf18c254ad30a13e9276187325da2
          ]) (by decide +kernel))
          (br 83
           (chk 6 3 2 2 5 9 (p512 [
  0xa4884266e4168aa55a89f5ecb41e541939a69489b9cc30642a4a9452af6121a62ccb6231d127849fe49c39bfcc3828d324e819eeb527a699ef051a3118ea62cb,
  0x27693a94485a651b0c911215254
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 20 (p512 [
  0x48f292a0cdd6a29aa0c9cff29693a7e60c74a0a3a914693f3dd3394b4449d4a11ac725d862352649dae0cc85b06a565a7c9d1062bcf71fd965256a4eaa60aa1,
  0x60af438ac6134596b4434e5a91891b459a1fed15e8689ae3457b2d84cc4588cf658cb10294a6ea4b4468c5c6ba7c475a24fcb56a2bca54cc9191d1ee7d196425,
  0xb0d1e11d49d62b8927c3a9449ca3a94c3b7a6709aa82fad48f334c317a66852e3b6f57d695ac24acabf05c5cdc6b91e13e99902639f6f652686b6a4e595592ca,
  0x2768bc245be3a9388eb3349506f2c58a514b504cfb6a3d4331755888cd23612c70794760a5aa122cb114264e9d9054fd86475090a524cd388a13274ec829a684,
  0x293e20d2e8f0fa296ab37908a2a6f27a0c141ad05419051ff7b52922498d344449a8269c9d034c90556c8f4f8914dd471d5e9214ecb6a7612f594eeea3c92711,
  0xffa68d34c974c152c841f4fe478608baa4a949fa6e9f32a9ba5c69a6ea35a921624713364709123bd97b26e85996caaf7555a99b118e822c9929441a5c22d9a5,
  0xa6c85412e945a39274885f32c31cd34de425d24587338296f2d54b08b34d5208b31e7e5348d3e60894ded2e334d72254632c8b08ec350c9fb34d74c87fd34990,
  0x6b8a3295455a90a13252986ff468b3a2cc335ca3669ee294b6d55370b5b6a6f4119b4593921444294c390a22c7222ff4dc3dd47b0d169b3f252a29fe1feac94a,
  0x49e0ad70618f26094569af67bc84a195f5946bad68266941a2c9c6992731c49cd3b0d16427b869c9cf7a0d346688b2d4a530451b5c609ae69c9ca3b36427bd2c,
  0x81916b5414cd065c84a32756a3fc91c76224fd4b
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 104
        (br 145
         (chk 9 4 2 2 5 21 (p512 [
  0x2dfe8bb2c4150922deea74f94d3791d2e53d4e5051ee7fcec7fa8ecb9f89f17ca5946296d35c99b1720a11283bca9aff3062e54d42484a85054dd8e65cfe9efd,
  0x745558e51c753119631cd755cb69f111312a50620b030e6489528315acb11260a2c56a5ef24d54119b1d4169a9b8a597c415ee22ef7179b7a4e96ff4ecabcdc5,
  0xd79a91753ca494e65a04c8996c735c51dae8baae5b09155575ae9d93f33d559493f5669a0bf6f1095598b378e89fa72d762c6ba77219e82f99ec796863cb62e5,
  0xa6e58537948a590a34a2af428d37a7c754e4dcc73349f9ae63a6f1d4c4a5d158a474bd52c5ea5cf717a8e8d39ba9ccb196cd18a8e88ed553166ab43150533546,
  0x2cd8286b524c4c7451b354a1ff1d5a9454757a0b11fe9bd56df1d568c7304ad45d5657ca8c74569630328a4a4cd4766e5ca8dae18ecd3131d2b42b63b4565838,
  0xf99ea31a6ab90b5c679ee9a8b935d37948a697ab935c7fad43feaaa590a9c8184c94f0353d3b459a6cb27e2adae8e850b1cab90cb41d4c11fe5c922854744f96,
  0x67cfcf74d43fcb5388c50e28d2c607291ee4fcf77f8cd50c7b8de9f9f67629af7312cf52c846793d61c3071329499a62f49f1299
         ]) (by decide +kernel))
         (br 150
          (br 103
           (chk 6 3 2 1 4 12 (p512 [
  0x10f4248b556a5d1f0917aba8b514682962a529614b094ba6645a3e6e63c4460834a94bd88a044dc8b6b91e122d70616ba2e0a7b9271b16a484a0c9e0a889af0b,
  0xa31ae18337b6a931d49c4b96120a6
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 18 (p512 [
  0x158709478668cd30e4f1119a7b8973dd6a4768b09658458f2469fa82c4490a82938459a7378890530c8b516128f16d90a4e58422c6d3ccde222246d84aadaf3f,
  0xa5475094f547a5c9d562c4ce98a859ee93c146187930d2e6990531469a958eadc4424d0b939052958e0b69755897a284ba972722e6e05b52cff273de9e25d273,
  0x98c25ee14232cd484942b511e32e128ea9414a60a630941e2c9b90633596c38ba5c334fa629fa828889fb553150241450b158e7b88ec268a335091054250b528,
  0xc12122954d1fb558895b30642514c72223290563d7c5294535a7c55a622ad4a699862b467561c99faa3da531849054463a8f1694c4a58890529612cb93847a42,
  0x5509ccc720a1ae1220a8385863a6eb2c154b88c9c418b53c94f174f84749182ab31b1ae4153152e4f0914b848f3170d79b98e35d09297555a88ba0aa555c469e,
  0xf4de4e8b851c9d4e6b8519a737055b26a735c55da60a4250530e7b270cac70c349e2285a131714b4f463c164e8b94b4f45f45d4e49c2d9cdaf5f3f84154e4690,
  0xca5257a23e221568f27d5b2713728d61554b188855c5eea3dcb13355b6984a94939ee27e1623aa512762ebe316a528d4ba7aae2231445d2755af4b1516133105,
  0x35af44fb2e6183fcdccb6388331d6305162a3946458d72c2a7aaabbacaa397e4e17d3d8bad46386f22cad6b8b2a174d31cad9395b4863aab8888f3dc4ed4382a,
  0x28ede4f8a31b69ea3c450b1116b99a61a171731cf70a9828a0a93052ad8a3157a4454b4851742d6a5050b4859b4d4248ea9a2174d9ba8e35d4d3de429397949c,
  0xacc7541a7a6f0504f
           ]) (by decide +kernel))
          )
          (br 159
           (br 90
            (chk 8 4 2 2 6 14 (p512 [
  0x74ff26f65adb5c5897b8eb3c4ddfecb88cf48e8d759c528ab448d7214a912645db4d3479071b23b2719a0ab425076db38a32adaf2129223d612ae4293d0e0b45,
  0x6e3a9482258b1d4a66e28c971ff034cc5088a9ba9a2156152cfa4254952c6c9b8e2359466b94b278287d315430ad224a58192e2b5168f23a628d328cabaf899c,
  0x11282a4a235b8d81af75304a4a96da62c165215646c93b3db46b9412b46bd5557111993354baab1b091ae28512c59b9894455b50484cdd2965c743564999eff4,
  0x8436d90a17410cdb2aea5eabb1115d7fa92678ff3351b216a19167d3151e3355d6bca488a1224305445ae33d5156d6d2b74114a6b8e3057f9595442836fb6c15,
  0x50c7d14d2f4fa22d9a8f14a5094655b5c5b5aea6a964ec66
            ]) (by decide +kernel))
            (br 85
             (chk 8 4 3 2 6 15 (p512 [
  0x48c54494b3788b5c4dc97669aea594542d4b98a72334b9534819730b19a4492e56d1b7fa3ca6b5e0a20d3932c82ae43366ea6bfc82d3cd78886697b0535e4341,
  0x9693a963a2b90385852aa4931338192e8d2aa4754724e7a23622334a590a172747c1434e3a23a94c6d278298f08b44a53378485e94b051a6422371d0af050f25,
  0xfd14b3fca38e87eb12ab8cd62a8b1d19b0b4a61207912790a3ccbaac753d88cdc2f9226097244927529432854d2e475314cd2
             ]) (by decide +kernel))
             (chk 9 5 3 3 6 19 (p512 [
  0xf91e6bd052948449d066ba941e5226bbf43fc5742d67419ae31cb1499573f452d86ab0911b475ae35dfaa31414a60a56529848d72248f2963ac59b8b2c75a6a1,
  0x4d8293188995445338ea42d73dd279eb4c8ea1223c93a0cb63368f858214fd8dcf50b23a8dd069a0fa52c7f3054a8335c93908913140be7f16e3690b5c6b5187,
  0xa3c54a7c52a8e364466e94b5e3a5956f5e43dd0b35e82908912e57a4854b059394920654a4f1b15b51d4a619af210978ea62fda28fd474829fa8f20a47997771,
  0x66ea69e5ae35c9b8c52e5aea323c7eac4a593cf44c4d7888a698eacd8494a831b42c5cbdc6b93bb5c860a23ca532cad29aca8a5619219dc4452a664448293254,
  0x4974754b52867972529830913784c746398b1b3deee264b125ca5618b127cb291231d3f1104f9c53725dfe63a9b1d4791d23a5b4445891bb5abb3753427cb644,
  0xcaf50930c8e8cecd2f9094466e4dccd2f46697a9f33ece3dcbda18f71ee9f30d272f71d5285b30cb0a8e226228b0a5b09ac2f6ca4485b48c751e9719e5c92244,
  0xd8a51fd8a112a6d05092831131262ca456d478d902792e5aea30a34693249d4a14b275e88d2f49126445a96ce1f4c329529628c346c1320661a2c5b479bc6685,
  0x7123c669b4894c87ba253723d528b11e214a93fc912c4991fe8929506554b39ae8d106a5116c59b84794a5492c41a2cad92142527419ae96c31723e94a3dcc79,
  0x4487f24c8f1f4913681ad26cd5899e25290bdca946c93894c751124f21536967f2364099d4a831062663320cf744894d250312111e928331d4a2352949860a0c,
  0x2a47d2e49f132d72c44c8548ca7f2e491
             ]) (by decide +kernel))
            )
           )
           (br 103
            (chk 8 4 2 1 5 16 (p512 [
  0x5d1b12e8fc9ad435d6a568cb3a84ba3ccb52a86124f4bda4ea7d048492e9ecde231d14a3fd2729e99a4e5ec2c172d2a34bd4de37411af11828519aeb55063b35,
  0x6860a9ca35e860a848da9cbd4886732c8b12e99ca4c752463c6c3298ea3528bd10693996a524c5e94aa3122970ce5696249c575184491e49529954b88192eff3,
  0x37292aa5049bca6da5e8bd6b860961304ca51527b6a34bd528d705f3fd1aa5a6c841734193899947372e6526bc2c28dae29e93a9290dec90a525d12671172c14,
  0x11b52ac458d15492c2172b0d2ed2a3ab22c63614a6bac6222c5473fe933d0fa35d7a116a723c28daeb5146bd8dd045b55d4cd6255c7fd2e
            ]) (by decide +kernel))
            (br 75
             (chk 8 5 2 2 4 15 (p512 [
  0x8c251e2ad4d305098bc748889394aadbfc5564288909295fe17cff61828f7699051692960ad3544fd1214cd2782bfcf71ee5c88296b27b4a63091115ac5d1e6b,
  0x3e8332d4a2e4832957a608a54dd5110698c259b2118e948a1425fe19cc12d8ff4589f20a848ff27658912b6ab22ca6b4c2a5fe93bf4939275596b1115693a224,
  0x69c9d962669ccdc829274dcb1b4a630934c5647d26b6956e6e389e51f1103faad1e3fc61b4c5b2adfa1e451a0d7b171ee3dd1e1ee7fae4b1a69095a8b92c43e9,
  0x415651421625b14aab4799632cad10a7e95a8f2866b69305311fa212ff0a52c6126096c7fa2e0a2d245d0d5519d275a9552126193e
             ]) (by decide +kernel))
             (br 152
              (chk 5 3 2 1 2 9 0x8da7aff49d0b11b594c56691b19ac59e94f51c4452d473ddfa2a6a2c251b42d1d3f57ad3 (by decide +kernel))
              (br 82
               (chk 9 5 2 2 5 18 (p512 [
  0x14575327d132a49960a5d0c16249982a229b9522ee56c24a6c164e639056baae3a2ee4cc394dd478dc1456c259a0febd96f50d57771ff111115aab6a6b367b21,
  0x8f4911ac71eea5afe69d6c8591a63b06ba5fc639eea2c9ca3b5c4eeb699952ffa688f0d7aca76ad9829f5e865a4f05444d3292534ff292ada6447a866b9a6508,
  0xc10a760c9c8dd360a0a6aae6ecd11e46a7a34ef6b11376b98ea388c741758747a8a6bac2586b64456128b5b3051a30d0b1626d27c4fa349ba8f610d77fabeaba,
  0x9829b9af0b05f7fa927b8999af77d2c6e0a3fd0b2166390b45ca3559433762ca49b8508ba2b59a51cdc93ad6ee0ffaaab37526ea4a64a7a6e53e935b1036b98e,
  0xa828c7d66ee29d831b8487f8ff8da96848cb638ff99c149d91b424cb22dfe3362eb52caa991b34eb660aae233d1112fa92a69359b863aba99bfcd711e26561b4,
  0x6127b4a8e3feb614d2fc9e668d24e8d85355bcda34c38296acd06b114c5938cd6ba8e6b111a7391fe9b89f103428ba6093e5898f0520ac516acd0cd34ed31718,
  0x7fa6e2f4aea92668cd56da6133511b40d623feb6224ff28e6
               ]) (by decide +kernel))
               (chk 9 5 3 3 5 18 (p512 [
  0x298a20ad730c7da0bf43298a17228d068d1aebdaa86197256daf051895060abdb6cd4485562f4519fe53ad484972abaac745c986504c52bf476b9598bcf622c1,
  0xbd84a9c52c84b5e0a0fe35f27095364e8ba073d8e87f93e3ff26b508580b6d39835d4e419cd7a4cc4dd8ec32e46546c164230c8497229a62c9d068d11aa0af48,
  0x17948a1172509274c889264a14a4c52f6ab050c52d53e03e73204fea3033469463c8aa8b955683051225ca8e4e4262e830a16293329aadcdc6d4a5552f60a4dc,
  0xaa69222f53d4fa9c8308346b0c6bae683054e450a8a7f87fabe7ede53782835eda53987051069bbf49baf431f3d939ff9384cd6364dc1c53d6b94e206d785c15,
  0x45ca6e9f8287eae4ff16a7111461cdc17a6e2f469314fd53e4e6a504b4972234653154d3f66a9ca0e1635cbd2ac1473d3166b098b82d4bd30e7aa38852f4c517,
  0x497ea8aff4de36bac750b0b69fd453dc797f8854ccd33dd7a236ff55d473dd6a35d9b218282e5071b23690b5c3c9aeb514617cfe28cf2ab28ed388d6d0903fa3,
  0x488e9fa793142a573055588d90255b5cb951c445a8b0c9c45a36ff24e6ba847fbde0b21051aad3da0a726995f35d4f27ac328a6697751cf71142a6ef4da5d041,
  0x791025ea36d30f28e946ab1fea7a3a216b4c9d751697f9ee85ccc8d9ef4b23abfd1682acc14698b5474bd538ff5
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
        (br 145
         (chk 7 5 2 2 4 14 (p512 [
  0xf4992903f0941596af088a126f5e95224217309a4ab6bd2a55eab16228972284b60b70961cee05e4242f289094456a52b1484a223ca24b94f88134e2e2e552a3,
  0x3d4f0927e4f66e5cc448486e11acd284b13f86285317c7d4699226ea3c15424fd5b092da4cab93a5c85aac505a785cc152d9fb4c96a228ea0a09f5ca2f094453,
  0x1373f8ceff09e3398c5b0b2d7d3f55d373f8673
         ]) (by decide +kernel))
         (br 85
          (chk 7 5 2 2 4 13 (p512 [
  0x2336623347fc4452c151654c849e8a0c148299b1d20a66c45165a8ff0613c8d636ae45f8487ea24cd548b922456973114144767a9895a506224260abd2a6433f,
  0xea5a66af4a91722051222552a314a4097a4c48918a44a045a8e64b4f266af67a54813ccc49abc5f51c44668a995e7fcf4cd5e947090e64754b0512d448a582a1,
  0x34c69a2d2d0f2891318
          ]) (by decide +kernel))
          (br 144
           (chk 7 3 2 2 5 11 (p512 [
  0x2af4f24dd272b6bd37c149f95a6793a14624d8244d5461a949bad46196a9f82952a10c95e8b516acf2b266cfca556888a2cd34c45a99e98ab45aa86122be0b2d,
  0xad2950914e88a6e33cbd97b9ec455ab54c4aa8cb17a8926e88b24a59ea8acd1419f9825788903a2aa9450509448be5
           ]) (by decide +kernel))
           (br 159
            (chk 8 4 3 2 5 16 (p512 [
  0x2cd66d2956a9f05cd060a1724e4b513b4145c15318d8b950498b3464aba5acf6223146d52435a349bb241729f26462a34c98296a8b84af45085aab4b988962a9,
  0x450914a1c5133711657986b911d84aba576233d2121168907c5b295727934e0a20b032bd1b34d422124dd5b62a93051fea1968a3045490fea120a19aad459862,
  0x1a28cc350c7413250a3cae2645f49849a22fd414fed318a508892863a146c527aad88862a24ad033369127f2829b82dc76968f84ad49b91b44498a8dfa46d274,
  0xb92828911661a828d0ad7ea12c908133cc551a84568891729ea34c982c44499464dcf246d09649051871b50c9c6091218ac1524b1505
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 16 (p512 [
  0x16c342d22898288ea068bc456a16c7f29b3d079819870550a9428dfa474fd1fb61af8cd26a66cf41e58a66c259227ac534c2b5425e952fd1422858aa2c265b31,
  0xf44795a9ec743caf6222931d30d0b4447f881a494937a7c3caf4618c328d3e30ca711651a7e225e8b126e58ca63a1e64e40d2785ae4a4a3a8584cde4c52e6221,
  0xc9af85ca2c1dc8b82c7696172cd1171ba386d192931fc331bca3938992bca747511192932228e857a351d42d1145ae4ad5e8b554b3c2e51d224f22e54613e9dc,
  0xfe8b83f637054fc2424f4182c741476f3f8814fc44445160a324e6e9f82b141bc794fae43798a5cabe7a13e14e9f1fd270528d1750b04519722391d13a9cc14,
  0x4389965067a3f5730588d6d090939ad3e11a9f29e223c91d1bc4c8e24093756d1d468de9f828a313a5186b10b39b0c8b24e579bc619e53f055c96227ca0c155f,
  0x4cd23a2bf3d4ddfe5045cc44a1474889428e92746e833d24f0b4fc149e942698a996a7228e3a8594f13ea330c518cb24e065ec750b829372e45e8812f56a64cf,
  0x50412d42a30c91ae6b3d16a5c8bd23a5ead43c946c99ec4
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 152
      (br 98
       (chk 9 5 2 2 6 19 (p512 [
  0x397a96868d7553438ff4dd474b3de325c4439ee8f14a5ea9c4f5a20966a8197a8309d9e9eeab14e7fa8c9b868cf6329a91b28d565eb5c638cd6886b5ec1e231d,
  0xf48d4ef71aec131a1b55746e7a14f0f286f74285a6869bc3d1b24e962373d32d761ff1730c9f8193740cf751c463335112519391d5425e93e819373fc3ea6e6,
  0x5ed055621ca36483451b7d574ab156cd21e464f48d8cd19b416897aab888bd0b929c2e6866589134a94c9ba88729ccb3255b3d048dae9ba36eaa3063916a5659,
  0x32d3718f1727e9bb245e8712825ec3d1a31d4245ca764c260e13799893bdd4b68c44c929a888ff9eaf45e8cb0872aca39eaed2788c5c52d7b5d8ccb4438d12f4,
  0x6853e068aa588b4456992b2851ae4412249188af67b1922250a46848fd46d3d4457a156cd2f665ce465ac699c24ff42e2e27233539559427fc5c9ea8e65c9e7e,
  0x328253a8d7a0ea439b4a327e5231c52aaa40cc741c4541574c918e50cad8558b96393f719caaf1722e7fc0e2231e12649b4528bf8a71b5fe29d868d051114693,
  0xea2e0734cb352915ebd17a3f5119ea2682ab0d12f4ab40e7b230da45d1b4457a94b244a517087c0e4648d93119ec1c658a730e06214345467b93f5340e224dc9,
  0x4a4a311b7ea525
       ]) (by decide +kernel))
       (br 94
        (chk 8 5 2 2 6 14 (p512 [
  0x295e42d3d2b556699933528b2d90b5c6ba66283032aa6b9a32d3c89d2959a52cbb17625d9a85a972da28cd47466ae5461214f4526ef455055a295a32d2e61307,
  0xadc6d197fa6685aac55c9dfa5d509212b08fd22cca3b83694b1b49da2ab3259a0f2a55142e50a52b3499939a7a7f1d19a81cd42acc9428c966a5aa2c267a11b4,
  0x4b484cd55506d5291710a790f30953cf459d1d4d517172a741a8c9aa8a9bc84295591a256c7424d7381a37190
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 16 (p512 [
  0x7b45fa344b90cac6c8c638c72644bab54b2d11a569ae6489720d4b3d2665b55f8b8d124517173032be57a5e47450fe6487f2b4d711a3448927706a596c260ecd,
  0x8527e51c0d354f8519a3194b64f3d6bbf441a2e65a0638893a36d145c39d0457da32301851aa568cb55645c8b2ad92324235a24588b6493f351132d8488dabe4,
  0x1a2abaca1c67a7e4ce4e33d5228b1981844a4e8cb448b2a4cf428a14e935107035288cb44b94fa8c4d4852b4a2d3d3f8d89f94a43c6cb3853d9e76a3c6606232,
  0x49da4e87163450cea563a15964657553446c74ac93f8ea164a4938c943031a68c95b4dccf81903236ab2855226f0346c50aa4fe40c699571b4267e22485294d1,
  0xd56cda855391d2c43b93e49d33516a68d16254c0c4ccc3288ce10e58e149f19c8a2848f3695342503639527ba94938ff51682142a513d339e49ba1e062c51d2e,
  0x6d3d68a6aab6b883b2cb935c5650e5888b1fe43d16479b443d168d8ca0ed110f3de333553a941fe9c93f6729703162a3a828fa291d141a78f7a2a34ad88da295,
  0xd4819034d4da4ecf59626f0b089638894e9fecb0d19688d4b7321075d32ab443d23bd9033459e85ae60e5fc68ac4ad2673d2b6a32663fe069ac649bc8c518a34,
  0xdcd71a26bd64859764f4a96ba1496aca68a1e81a7a21e96a07072e481b2e323452d40daf550d73467a3cace7bcd4b390f2cf374797510399bdc9b9fe81a1c7bc,
  0x29e8cb
        ]) (by decide +kernel))
       )
      )
      (br 140
       (br 144
        (chk 9 3 2 2 5 17 (p512 [
  0x44b146cb7a16d741d1e48d4d0d1b7a6f3565a7c22e6ea68d33e88b10a2e8cad12e507468d124ebb963551f493a8b074f83ea7cd107f68a0e8d2969d61a9d4b05,
  0x6d1749a872aa8b23fc5942a35a20bacb5ca845bcafa386891eb5588ff618c32168b4e8ae96b475eb5c2bf4b42c8b8388b296ae9ac518ff6f42dae42cd141d721,
  0x50d4d1a25a86f45b2c83a86b9468ff52caf61a0c425ee8393b2d47b8a1c0d0655b4507468831a25ca345ca7562212d132c68916ff2bd868f08d3688d63907162,
  0xae43e8c133e826193e186aac2596838bd41c8d5ca9d3a49d371822f9dca19feb91434693a2e4651b493d0d79274ee2d49d424c322d12cb0ca344fa41e165e907,
  0xb6b8cf2a4ab1aea0abca0a7d73435e83ead4328fb37112162409c449e4667d561232b2c22d9e60a4633c45a345d19596284a1d34bd24ea1b0c49f0a3ed753383,
  0x89963ea9d1a2aa7d2165dd3741c83c9d3e55b5c48dae42d330fa6ba2e0eb907d305a35b1729b8cf10960d05236b8fa2e60e48c5cb5d074fa9c3e847a7ca74eca,
  0x147d2123ea3c7f93730e8b072129b95743112588c3548ff0cb2c214c19b8a92c49d9bc4bb0c12e792bc6a9f2868b65868a4d0b32c8b83ae4425070be83ae4c36,
  0x434dc83b5cad4f8536869bb44b8a9a5366a19e8f2761655b5c6896a6ba9d7b2d1fe304d70d75b612284d12e8d69a61d5d41c8b5b442a24ca9ae2c6464bb44fa5,
  0x91d0c0a74495a8f3469a2b646d719652a0e58858d353568917409
        ]) (by decide +kernel))
        (br 154
         (br 92
          (chk 8 3 2 2 5 14 (p512 [
  0xc14689ad7a344c133cd753cc9a2eadc450599884b44c350482d1c3161e828794153e35d9f3756e373d05d40d1d46d8a2824f9a305445ae2069d20b232254ea3,
  0xe2a08d73154f8590ba3c24424c3505aead95f1b4ea670509bd756b5060a8e8d72829d315171a2629828ba3aa58491114e6669ab4b161e50511568c52124253ea,
  0x3b29c459875d2d267853d2da235cc31a254a9e9b1b20644a465785bdaf1b31da262c251a26e8594acf48c51d8d216364bb4452b1ac55e93b19e6291e8b29c60a,
  0x2b452b14cb068dc54108168a94c58ea1c5ea3665868a94a6a3aadb150f111452898a505
          ]) (by decide +kernel))
          (br 83
           (chk 8 3 2 2 5 15 (p512 [
  0x58eed12f7122363153bada86116adc6cbbb3bfc7fd3c818535171b6bcdc4460634dae99b2d3e3fc4ddae316b71b4ce82237374ec8d91b7f9ae671ff432a58705,
  0x698e96b3d29e5359632d56f70f768af54a1028db450311a64982c51a2bd51c241ff5d9ba7635e36999ee14a2fb44c5848d732c659dc7f99e8b1ee46cb533c7f4,
  0x9f659a240cd12f58221d12196a567c7443a0699b5c35e3a5e98aa312d2f4f7609966286485dbfe3a5e9ef4b9192d2f48ecf59e314409698ba0646a1c56982204,
  0x4f4bd33c05d9ac8746906a5628a53157aff0f746b0cad8
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 16 (p512 [
  0x7aa4b469b09528849ee579870527aadc742ca793dd7a8e8f782b452e46c8db5c4e97ab2a163dd4b112167f93346dae4b50365c24345035047fc46967bc759e8f,
  0xd4ad8487ba6e43b14629ef05ad94d0d14191d5354565bdc45cd1628d7314d18ea1c40dae7b87bb45334687f98f3753cf74f94361c14a2a921ae6e20a85658829,
  0x52c61cee0a2234d30547030b4a95fe57969304894f9091694fcdd8a29468a6e6b5ec6c1128b8da76cf2d33326e81c8e7ad7048b2d8a6b86b96b45244c5828bd2,
  0x65215d51509b7d352948e6ea7a7c4268e91abe0a15d9191b889168d2744f89f4693a14ab513b2951e0684c1454ada316132d16533e965593b88c7546146c12d2,
  0x94ed234ce0a4263a9f9eb2c6995a62a368189b9ff0911a910fed118685a8e48c2351250ad4c38da94505feab19e32c9346986a0862cdd7a9d04494b6d8d89d57,
  0x8612a5212b0a832362868bdd1718e1874f515ee4fa12c5969174455b4cc84a0654a2ef78e829b4b7fa77112123fd86638f74cd1b05102678d133e231d2122850,
  0x890931d1b82b141454a284b55049f368a6d0c998f740d06448f740d42a5468b530d0927c888ca38d544cdee9b9ac67a853a29af742505061a8af7a693b3fe0a2,
  0x5192e8daf4870818ea854325ab3c443fcc750e130512245cc760a460ffa5a068da8c8b98e8714ac38
           ]) (by decide +kernel))
          )
         )
         (br 150
          (chk 9 4 2 2 5 15 (p512 [
  0xb98b6116ad1206122227d554a722ead90983b1546424c518a68a93070813454a44a9dee3442bcd751e2e688af56c999a2ada96a6122c5344d729f1b4fc467abd,
  0x91398ba6684b1d968918f077b8889fad122cff0d2c727a7ea1220c3fe974d8bb5cad8c984c1c45982a751b14688c53055b2e63166ebfd4d711278ed25fa3146,
  0xf22367fa955b29652eb7171175298268bf5091a244ab641cc1294d73fe2e304a5345fa84a1c609e67a13952d27a6c5d5d111ad9164f861c45a2a72234311122d,
  0xca6a5d6221f1d535270a7479431723b4952c256a25c20ca751a34f77eb4460a0e4e95b4450740893d3c8f22307688cb2ac833048e8d2fd638d10c72062e68bf4,
  0xc8591e408cf23d0e41d4655d2c51937a5883d2ebb11528d72ad1d27a51a4ea59ee4f54b60893b2d374bd4c35ccb52c5c1a4812ae7926685a8e96475452a610b3,
  0x922227aa527542a291d30d1e972664f9520cac19e8a5a2c52aa546d77e8c12c48395a9f11e8114a4b9164cca32a49f6b8fa23cd756c456b170a1d750745c9728,
  0x42487a4e328fd1eea588b424a1aea92a58eb2c15a50b2d4a28450d4c52e3a619535b5344751152a8a444c94751e8
          ]) (by decide +kernel))
          (br 94
           (chk 9 3 2 2 5 19 (p512 [
  0xb612836285b4dd3b09f6099e34647032ad490c59993724e82a6f1d3169655c243060a998d655a731118229caf2ad1a3450940d3e33e8244455c8d4d62c6daf3d,
  0xb913ea5538a51e50547c75a22b42e95ac0c1c52922838bb0520e5590543e6e2963629ea2c1cad94583a3e671120e41c5cc5cd188c8c638ba45c82946a5226222,
  0x2e68246c141f4b98398267c754ea314f8895b0a0d9e674950e0a282a2c455a48c67ae509294388ff888cf60cdc5299ead8e2173274cd092954f432ce0dab51a4,
  0x9ee911fa4895120739829077b891416932362c749399e474fa3fc9f45c8298e8b9ff23628a0b145cb45491a2444d112262ae4be424ee4dcb941c760e2e4c5172,
  0xc38a6e8b1aeab2123e94abb539271fb490e27e891a7ca540dae25c714790316a732e4a553b4468adf078292349cad7b90514a294f77ea0e81157111fa2950782,
  0x2e0e57c8da07236b87140cfa8d19e22cc140d5b41e6e4ed054f051075c885849334ec937e9110b5a2acad11a260b5e6e595552b685a13071fad71fa48c5d5a24,
  0xea0cdc528bb83d6c6b93e46e46add248588d9192329445a7e6e27d1e836285ab4549236cf0d1459761ae52b447d41d6a37839b45031ae83a2d069f1164499e2,
  0x6ba4683cde92504889f43fd565293f4314a33ca5a4a061cc5ca9439973234fb5c9d94550c6793ed131e670724e6889f5299e3450b4ba3d0627d2331c52a7247a,
  0x60a4648c7d2e53e1728b5288f0aeaf8ff8391e4b923173074cc9ba3eba9f0faa89222d616a52462951eab68899a2d8e09f52a4739047ae66707145999af4314a,
  0x14a832ac679828bccc33cc16898a214a53144298aa7a6a233708d7fd6c26f3ba4a824deba48d414468a576ab4f24668926f724e
           ]) (by decide +kernel))
           (br 98
            (br 139
             (chk 8 4 2 2 5 18 (p512 [
  0x1533ad88329cab1ae873dd82504691ae41a05134b7ec74a586094afda6a4613335ab7372e51d8388b1fe88d352313e2b74ba790e52dff3741883b448b3054ea3,
  0xafcccf721c999fb8540923305a311a28a11a49f2a6a293e61a04c9081a5aae3fcc187a07119489f30c52ca4c94264f3d27a0e48b31d827b893ad6cb56cc126e5,
  0x82c28a2d3e4610f294cc40e5299a9d37ad927246cb0cb35e5293a9d391fe4fcde9b4b056d0f0f888a8a9b0f41d5d7f986819ae32612048b25fefd918c99983e8,
  0x4ccc722ca6a4660a9c35e
             ]) (by decide +kernel))
             (br 79
              (chk 8 4 2 2 5 16 (p512 [
  0xb9fec741c143feb681916297038398e20d1ef70d6819121f56a2128d3447754cb540c82a075b2e60e0be52ce68d214a51ff0305b1f64e1f58e22e067fcdd06a3,
  0xba27c0cd11a291a0ea705da9f3711ec7ae8c11fd8346e06a103b23d763598e6f93884a36ff35c2ec8b5391f035256a1fc39c9d3322c84a4e7f8fe29c67031239,
  0xd3090cf1114552a467ea12d1186186ff4ee6e31d038d891b5c8f31e129988f11e63bfcd71fa574fd4cca79bc0c30884a6737819b54208f63cdcde5760e32c488,
  0x20ca08
              ]) (by decide +kernel))
              (chk 9 4 2 2 4 18 (p512 [
  0x9b2d437b86f11d5256953c3c87c0c51b1d820fe3ed3d5f3de46294569e4a3286f743c28d0647b1d1257499c156723a4ed464f6130306b32d1a2773382b1e0e8b,
  0x3c4151a499826b2a63fe471b0d24391e6baac41c6782a846b91e305060d75590643cf51d88a95a2812be4795f23e6e8788d23d8e236d743c4f5ae87a3b116889,
  0x7a1fe6096a9991f272224787d5aa668d42e0a4cc7fa9c8ea168f1fe23e665a987117b8a13f4ab27441a0642e0a3dc53e0b3741cdf3309320e0a7d63821444fd2,
  0xa1468c324e81d154a4cd0391b4484d267a26ea7b442e64e52da281ab70714f6887714963aa74f1fcff9ba0c0e69497cc168a9d4615b99b2def1d1262898630e,
  0x55d26745246fd444999119ba86c7438a13127524481b129c98e8d1fe24ed729da263b04638c753cb226e99d75a2a50cb63acf071fe89828ab5c40b32731e0b03,
  0x319658d4d35e06535a24f5394cd8618f3785c144f468b0c9bc2e0b2952d24a49a215ac2c44a54199218e26e43a952368c45493267b450ad68875294c77e92330,
  0x55a36a7cdd3ba6a34b389147c2c304ab3694d6186d0a74691e35c8336dd461ce622626133d52b449487fa9b0531d120ff819ee638b9345091a263a451b05918c,
  0x3092305106fd3e85cc45035744789b9972742ebb0599b1c35d1a7e93729e12444fa29c4dc48a9cab82a82ff18e888a735e9e6f918998fa53d760e1f420cab608,
  0x85c1452a0a2950b50882a9c7d425227927a619ae274ab378a7112c318653a3461861bf505528c1469e44194ea37f8849b51e879dc7e907ae9071965291f05848,
  0x11113a659565c458eba4ea9aa52451a
              ]) (by decide +kernel))
             )
            )
            (br 90
             (chk 9 6 3 3 6 17 (p512 [
  0x1d1e8720e8e89f46d0b5291a116cf41c46c8b58a16a508b285ae25d1f09a38a52848da8c7ba67070a514b37818c64585f4fa0c699062f88b4f9268f2e9f5a305,
  0x4f68654a3e3a51c9b94d614678db5d07a488f25c42cda40c39a7d0b2ea0d42a50f77f903206832adae22ca2a04ab3587f0ba811411ce06ff508cf11a2c54b3d4,
  0x49d1b1432333927276a7284aba1b5c588ce5496735c818472e19cbe40c8da7c6bb628b5393d06f2c8c28d040cf606859b51e5355114fb3cf4535379ea9c81916,
  0x32742c54ccd1e8913aa19231138514b4336952a16589f59c5399647c0d1b11e509a71bd0bb3937a4c245094624f0367aba8387fc0c9ba1693b3d0713784e1476,
  0xc4450a7a5291214a8328cfa1f429cfa833690b4f8811827126e8ea2516294c927b2947527a1840a748b2a454a5d2314d47499cf68656c25e9a13497294be678f,
  0x62c487a4f43658bb32cff35d5a21d5632b272aa204d62b4cf478fa8724eb3a76126479955521852b1153878d799cf4554474390f9e9aeab27aaa90e538faa368,
  0xc68b2aa2a065d408d1282a1c9c4ba0e68cdc56d151e28b37505031af3d3dd57491275887d518a79e9371a283a474b42dae27ad156824a94712b4d747a7c93a1,
  0x419b9b48b9a232c589463cb45060ff52946d145cfa45c4eb5d121a2b13dcd71e51e27ad15684f2ec9da6703196a0a8a99c5d4e8b1674f5a22c68a53c16a8b174,
  0x4dc5096253b3c972c632cbea5479531824ba1d231e5561742ea049baad46d108bb2d079384b974a5bfc1e50665a3ea62053a4cd411ae93cf481bdd5627ad159d,
  0x171b4a0f1722e41d232e956d71fe216ad9b93733d233c8ff0fb3758860cdc8126e971fe65902a59e84b94a2b52643a293b
             ]) (by decide +kernel))
             (br 86
              (chk 8 4 2 2 5 15 (p512 [
  0x77e835e6663d45374f49390ba59eea19519ed54659ae5bd8e22c5891a22c795bcea99d2d3d688d154d1449d3b538d79996f4cd8e2c43e95d368c28b68a96231d,
  0x3d4ed332454ad109b8c56349a294545c852948390f1da16b1145a49a33d3dd3e285433dca4945589ef072168f6385896950c5ca90ca29cf2514cb58b448b9a2d,
  0x63ca54221d1722f116ba94a8b122e5627b858942545411a6ab0342868cdd03099b457255a2f511672c4695dda33d1424cd891727fac4b3cf5a35552941077589,
  0x754249394b81a76a9a9299d5442922a107988937424ea444889962c51f374b8910cb29d557fa82b12aa3ec4646d109346b5c49e224f4
              ]) (by decide +kernel))
              (br 78
               (chk 8 4 3 2 4 15 (p512 [
  0x5e668e8a587a468b0409e4205125926e8ea46a113f3314236a3e0b096590932cd783c0c25d96444b110aa15144294a4f4f74ba3c122a51d69a1468b60b5dfb17,
  0xb4858c91bd163b8a7408da8982a464dc61c6c60c2c8b848a123d5b11ea50b9514a582a244294a56d0e5d533102a52860a247050cf93a1e919963aa70ca4492e3,
  0x45c15091122949742e0a26705425533f516cb1224499e266530a73d43846a2c9f14e81518539476794a8b0cf3e942811722054a9f137459
               ]) (by decide +kernel))
               (br 82
                (br 107
                 (chk 8 4 2 2 5 14 (p512 [
  0xd29e889375365257a4e55a66534d62350f3d1569388b1534b94a22a38bbf44f666538c3839fe27655c9c4ee064594655a4f116893312969a66872de99a8e2f1d,
  0xde418afa9b5d3451b370cfbbd1d170324e1453e29cc34687f0a6a70a28b143331163ea0cf20ff459068d43933414c30813e9128d518a2da48728ab688794a4f4,
  0x52d0b48d3726e9196fa6d2416d3e55861ac658b4ecf2719e2da7265877618c385841a46d129ccb28d1a14e59575432053e34d232c4659a64fa9cda46c618
                 ]) (by decide +kernel))
                 (br 126
                  (chk 7 4 3 2 4 12 (p512 [
  0xea118684a2e234d31d821e5282a0446ac57733f3a13e27c7627cdf171a703508bcaa6ada6f1740c8ba0a9d9866f32a3ca888141440c7542205492349f2a51e89,
  0x444c712e2348525c0843b6188753a062e1cc8330c58c3e060f78bb1d030358ea768d30cde2048318f050674170a791860da432473abccf53
                  ]) (by decide +kernel))
                  (chk 9 5 3 3 5 15 (p512 [
  0x7b2c49ea61fcd6658830ed1611e468ba87559030911fcbf274ce0a10e58a04555434f58258d16479b40ed168d88b4455840a849ea6f4d65972838a15dc5d4f1d,
  0x2293a6717478d15742490a3448d558ee83972811963b8792eac468a449992e1230947a0e31d2918e369a25d08563aad96205075cc1542122448bb244675090f4,
  0xcb8892724e85861c9e06cb4dd071fe839ee58916b9524818c258893d3487a6ed33fccf689274ee0e0bad148c24379166189e8fed32c5a213cff344d35cc447f9,
  0x5728bb2caaa0e9b9555c8b93e9dc24e9dc1d33688d14cd9620acb85d0c41c494092289849671f46895b42c3eae4ee48c1c9e9ee4ed5daaa061954f5c481cf686,
  0xac30ee818f7174fe52516156a12934348a3494a669b9338385f93a7da2a720e172cb189304ab93b46baa48612047fd0e0628cb149d67276149af5c9230717521,
  0xb46d0642d564250b213490da24ed146a1661c0c849866321299a0e93a7d9618e42502cb5ca84234ca05c655088b4788510a29aa122cfe6d046c672ee6d432467,
  0x1a939071b216ab9b809f9ea15a25d1121bcc77b95e8d1274eda23793b8593e6d659273dc49d33524fa3691ad183a3c7b83b41d43478608e4912866b18283ced0,
  0x671a74968c1c22e861951b2165ca8e7d19e93d0ca29561b6aaa1933a4a06cb28e359273feaaa19293fc93a6745b3a930768a0c8499e7fa4e16c7fa2c63c2c679,
  0xb190ea4a350317d5246568d0c27c4322d1a378c749d035c88d30c889868b329dca1a7a890b15c93351d3724e772e49ba4f43099b4cfa3b917
                  ]) (by decide +kernel))
                 )
                )
                (chk 9 4 2 2 5 19 (p512 [
  0x1d429f0891ee9393e49cf740e8650ae444b0caf6587bc9c2e56d4fccc4cdee2e55ec78388706f5cbdc7d46caf47828a0e26e65488963dc8b43986d153aa60a8d,
  0xc125c891a3071061ae0d3fc919192e4491e11699b460e351821e52213e06755c816caf2eb5cc72e4659061a2818d465a14ba7b8d723196890335c8aec9cf768c,
  0x2bc1d8d6a704bbfc8f68aad021dc5784d508af3dd1ec783ae41aec12c5a217299b44d7838206cf41d723fb454e14e81ac5968b11235d1b0ea836898e32ca735c,
  0x50348c2da1659e3642d1b6785b2aca321646d714652e46a710e8f167939ef07688f74a41db1c9365a8441926658a72ac5133c47a5cc16884bb44af63842a8497,
  0xaa70a15c9221e48b43b2c32d1e9735d0a48c6b8ff8387f31d0751b4463b2c2fa5c518771970391a0ea70a320655b450644b04409274dd0b8494e6192733d7152,
  0xd10f035390335cc7083224af6bb046baa43795e6b8f78e87d94ae68a11eb11e41a31722dee3c8a158b2c44942558f22a49f2848909f60c5d46d73a835859284d,
  0x5505110d65d8ff1bca136a9c509622851e9711d4cc6d4392224c36a857223c9398e68a2ea120a9f4b884a84b924512cb0a745d425c952d70c77ba7a344a36b91,
  0xff0b14f551b3abb0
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
       (br 150
        (br 98
         (chk 8 5 2 2 5 15 (p512 [
  0xd24cbb15b889c4bf9435fe4ec943c93a168ea1287cdd7b3f13d669ae0cd224ff408db3d1469ea8b615a8a3648a709d2c8da68ad4cb0d15d9964fa84a0b261317,
  0x536d4f60a4254219a9ec167229ea0c14cb938279c45f1292fd04829264f92960d4128345adc442528d3894b091165da664768653c6f19ab543e2250e13376896,
  0x1e45d047ba4629543092e287afeb6a3a4eeb69b8b6ab27fcecb6ccc45cf652858cd4ed615953d2be724f55ba093d32c7112251a852384b1c4459a1c51129f372,
  0x28f3726ead9335fd65a7ab2a3ca4999
         ]) (by decide +kernel))
         (br 86
          (chk 8 6 3 3 4 12 (p512 [
  0xdb1c34cc7b7d2423d4ad12220c4469c6421cc5d68ad47f92ecd13d524d15ab5d1624eb13dc20d4a45b344ce9622d9a9dad53e11b494f490891a49a2a51d57b09,
  0xa2a2c847fd757b550659169720d4a11aa093e8b5a94527d415ecf452642949ee9d92112ea56696f334aaaee23b3f9bad49192e4a4731e49f9a56b45688bb12e5,
  0xcd3dc66db4668cdc2ad42ba58c75a62872145d2e52d1aa5137bc96f3feba43e7e036c848732b452e1aea295e7fc8468952a29ef3f27d6a3dc7f9
          ]) (by decide +kernel))
          (chk 9 7 4 4 5 20 (p512 [
  0x79088e9af5b50d371594ed0f9496a90d867e1331d0c24ba96a52d431dfe439861fec714e9f5296acb1a2d7a49492767a14e48b454911d2062e35d3eb527612a1,
  0x13370d727d1d88a821831d27d27a48a31af118b8cd14a6b91166a3e43455eb443f87d3b84ce526384a9135d3e47465c9c4fa5c42ce64bac3295296a14a5ac74d,
  0x8a788ad293a7c2da53e2d77175aa3e124cd4b4fc53c9d4914382a125ac8488a429714b17051a64c182a4e9d8992c3495d45aa2e82a43116692222d3b11ea3ad6,
  0xc914b8890e59aa51433e887a2cd70d73e94e9f3989bc7692242bb35c66cc1a67559ba8a819f96d584d78bad44ec8b21ccd5283354a8b4fc3fa4cb68be41a5c87,
  0xa474c715442c41abad38ed541a661d6cbe21ccd5566e8f1659b86bada17435297b11e9dd6d7f6bcfc31d375e56d66c5e220d329c83458c7b287d50e52524cb20,
  0x1ef26b94558686cd0c76693249cd708347e6c63b0c63a7d431aea191ecd4754aaa97550435ca95299b295ad7461b0a2ed0b56c5ad868624228c9f66cdef2516a,
  0x4cb0c9dae132a6a9f1d216afb0cb0c9c1251e85a1e58d21165adca63a2becd5351da2a9e93d0c388ae908715152147b5e7e1ae48cb7de63aa50879b9336bad45,
  0x1e9f4c150f1634c6349d3b42c2c2992a59a30d4a43d27ce941c5b1c334668fa918e91d42e762949961a2c5245b20d214759a30c8b5291d295229f47822e8691b,
  0x6a7b1e3a9d93793a94fa26f1d13e67d1404d4b6754d8e95f27ccfa291d1334552d2419a5a94ebb52e3aa8a7693d76862a2a3a822b6476fe87d45414f8c32a4a5,
  0x45c44cd4143494a20caf274a55e93e6694982b5c91a42152cd2958e4dc4dcacb1c6590a1693b34589322c4a7a1e9b8ca9946b0c9989bab
          ]) (by decide +kernel))
         )
        )
        (br 158
         (chk 9 5 3 3 5 17 (p512 [
  0xb2529c972419428d17250a7e4648e22295334a4ada52a2a6643d294754ab9a4887a668b12949e9eaea66c59f91d48ca487fa2d3e3dca75063a5164eb935d7b05,
  0x68b50b5326671714ab288f5c996628d714ea0c0c91af56a15a5a9ad2318e81b2c9097a538bd56aed1a2f4652d456b2d2f1d44c44ac941564bbb895b4ee522e4c,
  0x31e1e5152e514d740d1a48d8a8b99a23a4119b0345cc518a8d5aa2c669555298a24c41a656a43cb54696d3fca096b1d4ba7c8b884a430f25c9bb4c62d063abd5,
  0xaf2f54f8ba1e7bc8c408da48dee53946515234a54f4262eb5246c96295320cb12831d314425418e98a7708587a8a6494f34d235063a1658ac713784a8229485,
  0x61e5a99245c879432921ea5324dac5302a08a55c8a52e61e5a8b96688ea2f4162af44b89742a1e35d5b33491d156535e3054f8794f91a963a2874f504bd4cd03,
  0xc0c265965694ea0a6f1744ad440d4234d0f27ca5c0c695155a29ca5996d325c60c3d721756aa52421a58ec856a08b7fc743fc3d1264972cd04fc9eba5752930,
  0x8d42b4d0f036a646927e4228253c0c591ae9f508ad276a
         ]) (by decide +kernel))
         (br 162
          (chk 9 6 4 3 6 18 (p512 [
  0x1238a342ea9653492161f4b5b455b90885ca446843dada232c8533a48a7927b3a870b4cedb3f5cc14a195d9da92a5a7e2c56f4a4c5a094b21d23174a5b166f09,
  0x6f68865c9d0b11685d0e423dc459966b94f2191d844ed3349e524ccc75bd29ae847cdd2925293d0e4250e176d143918cb52cb6a873742e429988508f19b7542b,
  0x875b4c714c2990f611dc59d4314c7f9876d21ed68b19a334bebb49c8ecec56c90a2226d0d7737143029ac643ae76b459766bd264293ca5339f8ba9832113b575,
  0x9eeb527648af68256ca1ab76719a93c8461923909ee6b850d33213dd9a2869da34cd2424f963234754b5507bd0e43499484fa9355094a951a66abb112f541998,
  0xb342876f59450ecab7d9c17a6b99b4bb2a867bc8448596a7a869dd464e23aa38ff585473eada5454b2a36f51eaa56c30d176fa1c866e2ec9da9727242f716193,
  0x64dc81dfd4bad82eeb691abab7c84bdc9c4febaa7bdd5a40d2362891d04f753cb159c5ab16a35524e9084fa9f9929e4faf6465752125c22d214fc7968ad6c2b6,
  0x2ec69d6d992f645a9
          ]) (by decide +kernel))
          (br 130
           (br 69
            (chk 8 6 3 3 6 18 (p512 [
  0x693b436094f4fd3342c318ee1d47925d9a4a51d5293a5347857d0c61a833f6bae414f5d94a4616b29999ee4fd231374e63a91a770f0a660a77336389cc757ac5,
  0x3e8d29490a744a51d689755749d13e1ab364215f211fe8ea9eb586b299fd0c888af3fe42a08494e47bd749d8e8a4ccd392c3212734362e527d2989d0d127c834,
  0x9ba94a33b8b54491d2f50f53b0451922528831e51e19ab2ca46e29c7d438331062966b20d51aacfdfe7f29694b5c334a54191d3fc488eecd083bda968625c7f9,
  0xcfd2307790a22a18773e82aac54127c2aa34e7337f91d3fc29dff9d4391d3fd22122309ff2926e998ff53a7f210ba4cc3d4a21e7ba7f293fe7653047529222f4,
  0xf76694a87ca42e8e31d26e99a7e2793e09f5acfab1
            ]) (by decide +kernel))
            (br 159
             (chk 9 5 3 2 6 17 (p512 [
  0x2d1ec308547a865e8a794d4356cfa99a4c62a8c2be862a49f4689f528b3c9d335ea0e162167bd9cc52b63161f1d49e76b92a2aaa962bc68a8cb0a4e519ae42d7,
  0xdf6d0a8cdd769d8bb87b46520b528edad199b14578b2c85398e9461eed11ee8328e4e53c4e8b8c9d33486ce8f2bc9b85b285432a52e1d8ee292a94384eb1c971,
  0x841634747f19a655dcde42485112428eaee4e1872142cf749c187212665a942299baee534326e3597a9c94152c714ee2231d5b085aed0f9ba77414e63a4450f0,
  0x8590b6190b4cd06266a5c86b73718614d0e30cbb6690b20d4a11ad361c60a4f3b0d325e429dd6cbbb3ca48e83ec754a4a45492660c751a16b0b54441c8533a6a,
  0x6a5a5bfcad9460beaad6c7f5da16cd2fe31d5f61cbfadb619089da1683a0c9c33b951dd41aaace9392149ca0a9e59cbb90a1e8d21e93946a563c74335215da66,
  0x4faca17d762d4871a
             ]) (by decide +kernel))
             (br 94
              (chk 6 3 1 1 4 13 (p512 [
  0x47f8cd46c4427e6e6bd044cd2785849c9e4f8c66385356cd79d96c909a30b4982bcfa689a65b14a1f55e4bc2d0623a91b175b51ae4a08b0c9cf74cc46ce6bac5,
  0x154c19b852bfccd99c8
              ]) (by decide +kernel))
              (br 79
               (chk 8 5 2 2 4 14 (p512 [
  0x794355567939ff411fe6187fd4696bd9298597660c85a24853b274c5921298a09836d41c2d7206b46b454e53cb92bcc50f22bd724e98a4f24e6293b4129d9733,
  0xdd5f48d414a68611b372d468830da31d46d04468a565a9d4250c85b0ca70792bd9649e168d274cd5cc84499769182792228d0b1eecd1f6ba29f5143d0ba4ca48,
  0xadb294e61f3725242c3fa1755274b99393b52cbbd6e1e30cb99bd06ba42d23137688b9529420f51b0fa4b1c3fd962b34b478c154466aed23aa8b542d5b52e824,
  0x85d0441b06498cb5d8b91e52f672824798f94bdc4de520f2c32e6824dc0e3559dca494d06930f18a49e7649caa98b292234d09962aaa50ce458d4f94a722c2aa,
  0x2feb0885cdd4f60ca51123b430b58e937
               ]) (by decide +kernel))
               (chk 9 5 2 2 5 17 (p512 [
  0x1c7f7b9f43348d4c937ba8e31d9488d18eaf2744e95f3b11a418de4b8831dc89274ac912973eb2c93a3a9491d242a5a4c2d72234ff18c154f746b4463ae542a9,
  0xf9ee179adbfd6f03ed45965dcdd4717743908d1cdd3b2775134e3a14c939ee99e64b5a083ba944cb343fd0638d9c5a8835292266a3c30d9b43242334b5a8838e,
  0x294a0c84f7689fd1a25291a42b94e89312794ab2a69ee584b91730f3de8253c609734154449c3d4b9b83051a85ca54d99885a3ab2a64aad04aacce735d62b1c7,
  0x87751ae54a1dc8f25c419264792e3d304478ee2968fad982992ce912768ea6e34c7d1dc7a60a944b94a25c48abc478eea51e982b92421f63a474a52e582a115e,
  0xe8f1fe31b06423fc6197367a0ccc3c94661c418f27b9f45d8b68f4c91d1f4a34889125d7225c859962cf29525119d93b32d0b19ea399b4499a160e62db4d1e3b,
  0x1d261e2ecd3243270992864f67182b3b1682771461f4c50faa1d2469a466792f6719a30eb25198c49d0f4694642d06699de5229418d761dcd6ff14b318d333ce,
  0x9929ca59d91e50ca53787a96a0d245d8f71fc91b3e522ee8e12eb126463a0a6f21222a79519b8a331e33e8669a8e8d28651a964228f2917232d4a66c8463e6ea,
  0x4ee531d3dc1fcd71ff559d8b9a18c3474a3c3cc77b1239490b33c5ca3c47a5c7f932489729325229686a098e4f671860
               ]) (by decide +kernel))
              )
             )
            )
           )
           (chk 9 6 3 3 4 17 (p512 [
  0x6af44dca35356a2957a2a4791525391f211aebd08343a9452a8eaad110a528bd688a55cdb51230c5e9a2aa90ea5cfd0313768c8ca593a27ca310f5568ad58b11,
  0xf63b8cb42c4195a8598e34d0f47decada167746a95a234c4592e216b129d1aa5286be92711f3746a8218b50d1aa587db57215b5da1665c8422e6ea9a9cff21e3,
  0x3215366eadb29d45968643cffbd95fca832d279fa86ff24210c8e3ecdcad94e9b8d33fc4fc873743a3c9ba8eaab510665a76859751fe93a77551434eeaab548e,
  0xa1eaf638c734c794e8b2c9dfe0bb3f9ae91a768b27ca95a84f98f655bc63a16add4c2a56a87cfe6e10e919af211aebd1414fd372429da475b42d5a1a6a1a462f,
  0xc4fda281a4c9bc5d6a14f034ea84669ee5e879334f70c74dd412f6ba81c8d1a52c819a323504a5a53375091713f7fa529bb456ac50a5c9da64ed43022a50f27b,
  0xd56833ecb495c87f1aca19434fef75527f9d5aa9426ed31eea8df4909ae81ca44f9fe85aa8bb32c91a6eff27665976a71a29114eb95290327e8127c9fa06a9d0,
  0xcd94b4445d559bd244a5a29f56ad46994d304523b94d304c328cd317f095373e92233cee2054e8b4690f0b16992e1a77b1dcf35507f9a77b2527728642ac6aa8,
  0x2956d5412965a7c91c0eaa2b52343d728529a4a494cdd3b5385d1765f1c4c14f9490145d8ff449374a527556747d4b9294dd4609fded17210d24dd3fa6aa24fc,
  0xd1334176458d3479fcd71a7033dc4fcc5d0d8f510c7a09a24dd4369a07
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
private theorem m1_sub_0 : ClosedState 218 (0x100000012001002000000000000000000000000, 0x2000000000000000400400105ffe004280000000000000000000000) :=
  (br 80
   (chk 8 4 2 1 5 17 (p512 [
  0xb93cf487996899ae49c44e3f0f2ccd72969ecb49f88d974d596df4de1a72518e6bc2d0347ccb0d54a5970f1a313a38d544c9b23c8fcb496a4e94a3e89b5d4afd,
  0x29d0f4b953274a9475952df6554cb0fb87a168da4e9514331e0f2152d672d10f90a2621f4b137137da7464ab2a5883b2cfb4d852a530f28da64b42560e89932f,
  0x3eccbae8a71d487a3e57b241c566859366fa69f48388fc1d257ba964ae42307074ae16a193608f2e90b0976b4c69faa487ce485a9a
   ]) (by decide +kernel))
   (br 146
    (chk 8 4 2 2 4 18 (p512 [
  0x51f596fd26e4388fc9cc78980f48ba45524ccb415252bdd4b96a247d65826e2610ec746ce2fb0ba1f64249d2a97599a6d50449675952c71968a2a54a53e93ac9,
  0x391b26ca9c9e5a46c9b40d27a084bc9d031f71b9b884c9e86b317a42cbd969091569b53c4f95684b4c6995689d052a3dc85a36d323ea0a7eab68842e5a67a3e9,
  0x118df623ea38db5996a8223696d6d270734535d521123bb1cd734533a1a9c5552d42432aaa5665ab11f65592d4ac85ae2ac7da8296c9d031f71b53a6c939363,
  0x45c85d554110b519630724e8ba7da614b4892e55a5483a8c519561d20e51db4a299e83ac65a2ac22e84b5d07699569508f2547223eda8399eb11a655a8e6ed10,
  0x9f244b11565313e6d13e488d3245562acda8f17d699f608fbeb4cfb3caaa53d1141e5a41d6184a543f903
    ]) (by decide +kernel))
    (br 150
     (chk 9 5 3 3 5 17 (p512 [
  0xacb216958ab54d0993a3e0f74ae2285b5d1f46cd32370f2362ad1bc29274ae8a28ca74e6aa6568885a568fa1e95216d56592713ad132c3464e8fa5ca6c3d66fd,
  0xee955590f45d1e27cf721f079b95f2668fa563264307107579ee53c5c4fd2e99a1e7bc2d430c983a6c4fcf78393d3349ec7c4b90652c1e1e2a4a52acc98ba25a,
  0xcc9ea962251faa8fb4853731c651e54a49ca6a434b1a67da2f5322ea5a43374a8b1254ada3e85ce54d5589712aaad34653a92124e49e969538b5c4b84fa8aa99,
  0xed50e258a7493a3d2e9507d63887a55aac98392745c42d45939170714aa5b4414efb8bc6e561635ceb223e8e51d4b0f45c2ad4ad112e25caf1f687e652b078fa,
  0xea59385e93a52c3d3633d0f12b8519e9b24f4f1064aa96d55495529442d71b2aab371474b94a68d149390f22d219baf4548cd4f64e8bb54106d587887a2e21e4,
  0xf1a6596b266a8b071f614e7f42e2e83cac49d0b9c885a4e950ec7c9e99aa5853a1ea59ca9b515eb446a8cf1754b1c49ba96bd13ad5858d51174f95e9529f4513,
  0x928c99294878fe8d90f49e7a47d469529a25545388895486728d36574a92c686bd2aa10747becbaa229752841b1c9f558ab46cb13dd3613267a5c858d6ad99e9,
  0xa
     ]) (by decide +kernel))
     (chk 9 4 3 2 5 17 (p512 [
  0xd9a7556a8fb2ac88a642f56655a148899451d554a8cafd0d387a6649ccb26cd3ae9fad5a095d47ca8a0eaec9c4cd363fb2c3e92ab314a5789b49e0ecd35d933d,
  0x5085254a3d164e65a864d927689292521970744cd1be9e44d97d7d99455d561e099d36aa63a530f7e82cdf62659641c47a8f0f34cfa2ea545664dbeccb7d1fa7,
  0xbe95346eaab332c3d8b20e94e29cfa4a509aab55f66992b7e91144c951f468a56236b332ccf7db3444ccb7d91b255092ad66d5a0844d4e22452abd9afb35d934,
  0x21f430d3bee14852568f91b1447d25cab87d55a2222f707b99a3e89568d54a5b09293569e0f295214a54d88f2ae270f65bf4689aa49c938c725c83a3667994af,
  0x93e578578dac9488c921e8ba16545131f54b2c87955379924384f55c3d2f47d9365492cbea0f4112ec94a8970cd21d597d9966f0e2c93eacc7baaa6988fc3cd3,
  0xbd04ab261f591ee1c54e45
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_1 : ClosedState 218 (0x12001002000000100000000000000000, 0x2000000000000000100400105ffe000280800000000000000000000) :=
  (br 87
   (chk 9 4 2 2 5 18 (p512 [
  0x642e0a23c4794c3b9033d6288b5a8ba855906b30522a2a85d206da84cf4b8a267b8f2b5368810a55abeccb3e82acaa84b152d2cc298532ad062cca989c153aa1,
  0x3c99a73076987da0f61144812125289f1eca32950f8fa26ab1418aa1e89a0e8f22b451922551320c7f0f63f90637c150f25d3a1e49747852b358eb393cf49699,
  0x4ec7c2963e21f073353aa2ccc41e125149d99cac22e8290f338fa2644e1e83a3c1b55647c7b7d88ac7e1e816287f31c4a94acb20a28f153dccd8fa1e33b166a4,
  0x89d6499a6d40b14928da6694634cba41d2d0ea47d4996aad961bc379c4995984d1e5090d21e4e2c54e86598a0ab343d1745058a9d40a546588ac5d070953690f,
  0x94ec7c339970f0a592a0b073982747a668472ad17bb8b539c7c55a2f130fa2894189c3c495a687c1d1e20c2bc4cf70b566a2244e2b570ce4ea26658e247a1c4e,
  0x244492445511b4a35580fb272a4a725424558b3a5952649a67d96f2a66b110c53a12c4f95d1106d4f946ab0f719d07b08cd3c8a288a74e214b2714a5186d5587,
  0x4564e8b94c3fc24870aa38b3a54c1c1fc8f858a91f54acb1f64fa4a8995
   ]) (by decide +kernel))
   (br 138
    (chk 7 4 2 2 4 13 (p512 [
  0x317a629468f18a819588b28e3e46c6995646c8f5ec44314a9255f66ba0469a8a8d91ea58b81e8ab2952150bed8e1568732c8f0a52acbd9e98a3550e4abee1e9f,
  0x564843fa451e135028fa967a548639749ccb47d50b5c2acd52a63e1433d2049527aab7d8939a73d63c3c1ed16699464d5134ae8a28ab0cad1ec50ab23e4e32ca,
  0x2a49294b2724ec09223e89ccf54aa10a2a448155869966bd1f617d
    ]) (by decide +kernel))
    (br 75
     (chk 8 3 2 1 5 19 (p512 [
  0xd6a88ea128c24420e2867f4196b547d274bd92aa48491f9291e4a83a916a12232504aa8acf4464aa90479eecf47e4a7f6586314283a4e51c950f196a4a55f6b5,
  0xf8486ad065a3560b494a8d50bd8292aa29aa81c1c3f89d3460af710ec792acc9689148465b441bdaebd2760a1b4996a8bd10f6aa551321c85c15f6ab0635b47,
  0x9a23c6f4d60a2aa424913250acd13622e87d454120df665b54275aa64cd4a8a9a6a93220e9d389a248c167a33443d9a6ac1c88b5c48c144e9031320e8bbec6a9,
  0x1fcc7222d110f424aacb5
     ]) (by decide +kernel))
     (br 79
      (chk 8 3 2 1 5 15 (p512 [
  0xfaaca91aa9a98aa57d84f64e4091e6aacc47896cec9b93a9442916c52a60f0f21217a5a1bc852944954a2a4b396975aa1533723d1b2158a2ad3d36882a94faa1,
  0x6d4a33d663455620ac554883c1482aacd52a54641462952d747cc711162c5cfefb0b33c8bd5584db02ab23c5493a528f73f91683628a9658c50c26a98abd0c53,
  0x361e4b368893b459e4f5ae4453528282c9c2d91145a1651b5c4cd8b172828155c7c1665296d3a5644ea94a9459470722e1bc8f2231733da6638479030b1a2c74,
  0x50462c152d155628f282cf44a8f23f946156c58892d3362e2559ed119e6998e55834c44812962e45d97251164da
      ]) (by decide +kernel))
      (chk 9 4 3 2 4 18 (p512 [
  0x6a954220a89b5c1cd8a5c53d82c1c62ad5461324d450b554a5ebec8f96d44d3a4c86297c4d18b135296a414b53151350c1e1e18a790a29690c82a268b28d568f,
  0x9963bec2191681c1d662d5962948ba4a2d6128b40c4586b3354a736293310589a232745d212425ecb5ae102d322c204da96c1c268e69086bc150a1e8d131cd79,
  0x196918f93d898c52449d3fbdc59b1d560c72fa74b533d4627e878cd2847328e3e1f6261669b44cfec5069bee4acf142c735d528725a66865638339353549d494,
  0x55857c911225959becd7639fc4e9354963e415258386f0fc6699c379fd9609d19d0237a859e236b51fccd26c43cfe8390f19d3650bdcc71ee99599ae04eb14d7,
  0x2d75288b2447d0652056a29506c53ecd75492d1a29d204649a6f71cca9226b55189d14a771b44726c3ca0c88a4a24b110c5351c4814e8db1323e3c86b4c922cb,
  0x51ae9d0de90a54329a291828cb3dd212371f878d10cf0f7d892996b3109a0a222649d1ee3e1aa9b19ab365bdd6a0c240c7c9ea3e89b441a305314ba414c54e90,
  0xfc21471459a66f5590242cd73458e6790520418d66c70fb85b3d420a0cb5aa5ec94c5549dc315ae314c75596a35d9e13a3155667b5e3e35cab1571f3ba8c6b8c,
  0xa51f42663f3d5244e96622d5613a8b2cc69aae7a17e921bca939af65ad727a274559067920684a5b0759868becc921e54a0c8b669ae2ad7ac70c56049f9a65f0,
  0xaacd34592717e1231509256cf051ac885266a224449d564ed66831f44d2182847cfb44d094e865aacda6f1565f23e898c5368ba1c48faa289cf53b059a927116,
  0x1f9064dacd0f0a94e8694d9ee6f17ca2881a85524ae4e0f46913af74199cd31cc1e4b543c41ce26f5984dacd421f483a8a4ac95528b02f
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_2 : ClosedState 218 (0x12001002000100004000000000000000, 0x2000000000000000100000105ffe000280000100000000000000000) :=
  (br 55
   (chk 8 3 2 2 5 17 (p512 [
  0xb10f389369728c4a90a33a9daa19c5b12e9b52bec08f0526d4a4a93a51b4425e3e16a7e95f5354a16192fd22aa96b825a54d71546094b0b20aa97d885a95a273,
  0x735eb252c144a60e6b93a79339472b14a4a8f715cd5256fd10e4aa05963f44e8f29731dae0d5294a6cb4dc4c49d1b17d576724e4713249b9ea760a2748516c9,
  0x2a60e673297f12efd26ca940b2c4e859abe9d4a51d29dfa8a8439ef031054e9028aa5e3e2560e25c6526c8152b5c29d0765865b549d35c811952e0d7208d72e9,
  0x33a6c431ac5b0e24d9ec5a9fa3a90714a9b24a8393e4dd3daa0da54a5c
   ]) (by decide +kernel))
   (chk 9 5 3 3 5 21 (p512 [
  0x63ec59ced17196839744288b14c6b25cbac71d434cd52e8c6415a27e9cc7d9aa59c6d4a15e53b54d70fb359ee599aea50d6a1937073447bc74484957dad5029f,
  0xaf698d185c3e4e47c29e3f29226929168123e40b5dfa2048787e6aa5c674da9453d6a21efb32daa6385729cd32a6366887d99643d0341e76d51aa59ad51b346d,
  0x7d90365a1c929f641c44d972b85a5d6a255a28118e0e6cb3ed5e23ed72bd1612afb4944735d2e18e8dabc57a5c4bb448aa2e9bb5da625c3f08db4df6af18e578,
  0xc9c3eeda4b91632cfb25e6e21e37252ead44592e49d4e5195e14e57b2e4225296c7d2523ed77ea3a166d58a83388645acca311c5f20e356563ee4e69abc458af,
  0xefd9292d68a74a48d74ec7449c9726c31a9c8fa8c598637e9164db2daa6b91b4ac547daaa1f665b3c5f92865c965a1ed073ec678fb3da0e972589cb552d46ca3,
  0xb12efd5994605e713f451a1c699fa9953b548da7a9483da522658e2652eb30e2a76a929272d12ccc935dfa851f6136c982a5a325fa2cc8f95ec91277d992d523,
  0x264b1154939a31b4a492a36fd0632e9924590f24ab6a9a89c2cfb21e5654915e67c960f2719e9
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_3 : ClosedState 218 (0x12001002000100000000000000000000, 0x2000000000000000100000105ffe000280000104000000000000000) :=
  (br 142
   (chk 9 3 2 2 5 18 (p512 [
  0x78296a1164095282b5caf1eec3a062bd025a9164dd05c09a3073224f57187b02689179bc7c4150737a2e8f91f57cad8a4f4a59379ca0a7eb148dc9492ad6269d,
  0x67290654dcde3e4dc54b3c7bc5ca9909ada07072a69bc7e4a149c3cdc8f4a4839ee11e854543dc8b14b330626b513592a5a8fa1e12737ab21bc8b4d837a6e7ad,
  0x1f21e2584b20e879cc6b9966e556537154829556296531f44c47c1c9ea0e408a594a370f11ed357b1454881a0465599552058a31462a0e8f2cc938da31502529,
  0xd1b34c95e050234d1f3ba9d0a11e9b9fa94b5c9f1a220ad727e3e4165689aad1626ad710e4c86f47e6e69a9d464dd0520e6b9bd0f0a77b9af1321e89ab292a0b,
  0xe35d568dcae4e0de455038f90592b5c23dae68a369f0d74091f0724a205ee43c7ecb63e974da944394e2ad1e8783b9bc4b1648791e4fa4a34d0fc0a049a8de4d,
  0xdae4195e47b4ccb25665c164a06bd260a87bf4d18f90f197213044adae87bf6263dc4b916d18393f34c9f10982962d12bc409564eda31f0d6968f70710241e6,
  0xf70a72acdf05156948ba87b2c115213f5374d5ae5784
   ]) (by decide +kernel))
   (br 78
    (chk 8 3 2 2 5 18 (p512 [
  0xd8e21993a061c4e64d441d4e55c9d2d6a91f45d137e8fb35c8f99e598fb5786f33caf26ab30cc9c53c0c6ba0e7314ed50ab37a7e47bf64a0dea72cc599d5a291,
  0x37bdd36d79293d4952b14e2ae7e47b5dfa2bd6a49e0e0ded710a3ed1387a9cb512712c6b21d1b1ed4e8f24e20c877d892a1c8f83abd8b090af2ccd70c4cdce44,
  0x718a5a8b53a92a414839372534702fb0a258a6a829950e16295414d54f457b14d73451e550af18d41154737d9ee5986b97626878ad92a5d1cc8593542e569e8,
  0x3447eb146a98b59429033447b8ab7e8fd41702d71ae68b1d163447eb0229b5c179a2831a24090a9b0b53f5052bd8a1faab2a5056bd046bb4c2d5052bcd7629a3,
  0x7d8c51ee6755966518a335d3616c6a9052acd5c0a7afb3441b8537bb14369822e8712cc9bb6b5d0616655d05394d41ce834d5f4fd
    ]) (by decide +kernel))
    (br 150
     (chk 9 6 4 3 7 18 (p512 [
  0x541ca529e83975664250745caf20ecb0af7da0eb39594f454378b3528db07aa93733d5312ea921283a4e57884cad074aab690bec56daa8d92a0b4a52eace4ab5,
  0x572522ab1292494ab4ae2a23e2e252978fb5c8798e1ae4ad664a4ed3d3ddab07083319361dc8392932d193a94a789b8390716236b4c839548798c879829b7d93,
  0x256732eb4555355219a892d3d3b09745d498f91f45e4ad77e86bc54929aa9711e8d956265258a9b47b90b6b966fd4d8d552c47e2a1549b82cf4828a74dd2a4d9,
  0xc1507848fb4d53d8aa5487a2ea584fc5c57c3e2a908b16b9a230482a96d7424d51076ad548f9961aa9535cb14860e1956dc28d5414b148657251f69d8c2d1858,
  0x52e8ab25c5395e4bc9d433681dc911d6d65d54c149da4e8faf2174aa9c8ab46d22fd929250b395d4d2924a32cd13684fc9d213dd0f9b89f91651b5d0f478d194,
  0x3e7a2c499689b60a22ed71ae208659ae5d1d5231f7e8cb3dc48c5d1b1962a4cb489ef071f62a4f783a37414844b8488ab599384d23d4910bacce485d04d11665,
  0xa84b974a92929eb2d23072aa9e88124f0f42df616727554d32a4a499654a460e35d434d426f278fcf48591f49d4ed11ae9a8c1265a243c559e9344ae169a9274,
  0x13d1ee9ed3d5520a8b92b858a94dc948287552c55ac86794e9ad654f2e96d0f4910d349d4e599767a4dd1f157274ee4afb27a2ccea32cb332830acca92
     ]) (by decide +kernel))
     (br 158
      (chk 9 4 3 2 6 19 (p512 [
  0xa8976086a9a2979fc7c6898a0c5accdc6ab263ef723e8285d2058a204d5598c944dfaaf22e1071549505538a72be3e18f156b9a27e98a17447c14c583a7d4b27,
  0x23f50944d560f70543d07425134790545d0941d1394abd8a40c59a7e2a9fac70174aafb63a061071569a124262e8f0d3304838a9a262c3c539aa9998b070e62,
  0x94a55fa08a5645dc68ab7ea55a20c12e94b45d1fa4932d51b44152ad78a8c927c81109429b49aa2a47c8f518f207b45e5689a0e8f43c9f8486f47edaa72b22a9,
  0xd03538fb4b9af1f1ae5654f6987927caf62a131752c54599ae35c7610a50caad78480ca5dacc4d0f9c8555752531a156b2255714fc89b04bafb6a89128cc7156,
  0xa6520635c55dc4aac5b68ab45e1221287974991327dabcb11a67eaac161579758a814a8d523ea99566bbf46aa6d2228ed70d76990f4dc853328f2b1f61aa60ab,
  0xe879922acd713ed343d4a22644dfacb3edaa53d0f08f2acc9848aa8519240a0621f0352a2c23d4ea3272aca1223cc2af62c5c7d9a64d8410ab1735d8a19633ca,
  0xee99a0e23cab3450787d0c368ba4793ec510f7e90f3258a839f6af52c7c7e98a99a7e6785a58b334fe0e4d4a3bf50733d39898aca670541d3b8fcac26e272128,
  0x6bbf4fb06326c822a9f6d51fa5bd3957a062bcfd51b16da344710c94d61e255ae68bf4255fa6ad0c6aa6d22584d51ee4b821557056bbf44792e214723da6c415,
  0xa3c84b1e7e5395ea799e839ef132c23393638a8644c9a93681a95aa0f69b1c437a6a2beda4254ac5369fb291aa4d8af156579b53962831607055a5392a94120a,
  0x13550c5591ec51092bcd5629363143558ad352857d650535434c8b629366ba96c258a83073f47e84b
      ]) (by decide +kernel))
      (br 54
       (chk 9 4 2 2 5 14 (p512 [
  0xd95e93c95f64dc9b9036d6290715e4d92efb32c85a2e4d90b26c57b163e838318aa5d7da3c174af7d99651e0e23c57b14de2a4fb4b9cc42ca93ee4a62a069ab5,
  0x37aec4c2bcba3a87a7947847d5e6b93725214156a52bca98f9f761161b6a134103251511f058f84ad864f81045c16c36d20d366ac510519f379290b8a894c54a,
  0x4e0e2770aa8485d1c4e640a0c1c5564a9fa8b5787ec6c3aa524a8ba2148b399bca51fa814f88b2bc52a1e8f8eafd1253f54a5052941d2557c145794e388af1c5,
  0xac88f2ad27a18a70ecaf2c4e22bd5244c8f93e37b5ca590b1c64b2934492c6c29cba3794a8f7ea544088334c3d8e28b23e85558459bd360b47ba9a7ea14879e5,
  0x335047b5e4b273188f1ae7d995361a64d95665c94992268f8bab0875358a88fb5c5862b1314e6508f10e0a5388f65c95faa5216938af2ac551a2578aa858ea3b,
  0x15319155b5c53b4423c9f5594e68a44658af258c1378ba23c73194196c
       ]) (by decide +kernel))
       (chk 9 4 2 2 6 16 (p512 [
  0x70d7828af899134148f92b89a2cd39c882c7cd352e52c5196899ae638a732f0a23c971965d3386b9ef91a188fb5cc5256458ab6598b132c59227c8f69c954afd,
  0x6a2a8a1b5c65abe0a18a68c7c68c9e1e958991b156525ae689d44ac65255569484793e37aad29929a22ce368523ed5488a7c1429e3e8bc4d4b2da4fd1f829a6d,
  0x4549ac15174a89392b11e752055ec50de14c6587a56da558f91510446d4e2ac635789b548579550945b14174b1495ee43cb12ad162cc7b94e87aad1b84a146aa,
  0xa96bc9c09aab6b9962ac94bde1285156828ab162d132caa20aa3a7e59b5ccb2be12959293b4942555e519ee3de72c508b25647902af628f720aab2c50a24f57,
  0x58a23e61d7b5a533b09a28f4dc59e3e3ec2d154c13464f1b24a68a4657352722ac28d56a9c9c64a9e4fc5c314aa84a7f296b95e0819fb5c51a9ca92bc2bcab17,
  0x258420a30c7ca94adb42063e46d52558a849d5e5385acdeb24122a818a99b915a99543ed2b5796d53c6e4ac5053c094f5864a4947dd3d6a688c088de06b26890,
  0x2cc7111b23cab2521665a0e20e2369595beccb20ea992ad4d113746d39c0ab
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_4 : ClosedState 218 (0x4000000012001002000000000000000000000000, 0x2000000000000000100000105ffe000280100100000000000000000) :=
  (br 98
   (br 155
    (chk 8 5 3 3 4 17 (p512 [
  0xf16b4cd3955c4449ce240c0c53bed3e1cd411a3510f7428e665946ab6b86d22ca310288a7485272a8a95931f11f5596f40d3f4761247ca734d07212c999a1f17,
  0x3c89a1ed140c741973f10d5626c95598813454a13aab43889ade4ea3a42c3c59a263bc9ca893b390e7330fe1ea4f0313512cfb82a8d4e26ca713a23b33559070,
  0x3fb5cf72ce4f1314ab3a06689074f91e89c3c26b3b5396d206b35aca5839ae29c8b28e262977d2d707344d744e4f29256839134ad56879114251343da21a6f74,
  0x13f27cd89f6d70de649f626435e12c93de2234c4a93ad7445a23ecc940a83252b281a8aa0827d2ba08d19ab5c9d9a70784c9c658
    ]) (by decide +kernel))
    (chk 9 4 2 2 4 19 (p512 [
  0x1cab878857da64ca0fea8a9c538f24c8794a9070f13aac9593dcd73c8caab0ab478ba0bcab4eabcac8fa2755e55b4e821f42bd1711393d064a44d599aa759281,
  0xf556598fb4a5795642271d879f75121ea8da53a13b1d4543f9513454e5795118c9532e265460f0f14d92a3e2662a87aa268becf241c5391e89c3c3fbec29e0e4,
  0x8f8ab89a0b356888ac5c4a9331f1fb2b23f33212578c2454872cd3234d7a8f23e64a4a424d142899c5d0fa58fb6690919a84e35329d88d042e8fa4187f082853,
  0x49d29a39470518baa72ce8e99b68af1bd9a554bca76b2565090bc9a6b2be8a69676b478fd6a8b32acd59aa54439664d5aa55a64c222699c7cf75f51743c94d1c,
  0x163a52dbcd58791164c7cfb9a888c1d1713ac91aefb95834907ac8bd4ae3a84a749932427695dbd613ed3a429ab350f2535565ad35b0a8ad193d440b29d37932,
  0x293b3920e4e9ee879cc2551e4e9f447cd755a1622c927688a2e20e9d14ad103dd8bbeaaccb8e9119dc3c52b263e7d90510fb78af22ca35590f47c7e2652c6882,
  0xbc1955555c453614ed1295119d9350f232a745594e9ac448b90eaab45f64a52723b118393b2acf789c3c23d4e36956a286d21ea5a3c36956951ee7da74348ba5,
  0x849354c8fa528b3a9aab1332993b5cf782844d5652c9df652d2b3ee2ed12565162a47c515789d10795d54579ef4b69c442754e3de22b094f477162c311658ab1,
  0x69c1c15ed31691e5a69d3ec25a660f2509d7dc5c40d3f12b3ec5d4d53a4cc9c3e92a4ccee0b1f14e10b27849fa7b881a26
    ]) (by decide +kernel))
   )
   (br 62
    (chk 9 4 2 2 5 19 (p512 [
  0xe9fa90cb481a667ea5b0592818c9b8fa27052a25145d82c75a2a50816590f4b51f828f73ed9a14e5860a95162fd0812454e9d13aaf09b3c8324ea4288a964ac9,
  0x3a88af423c971be0a7db5d1722e8889759a7c47505445aed395b4435da64d97a23c4b9aefd41ca4c565a2cc659cd113c87382911162889e417b212c4f2fb2225,
  0x969fa82ac506415151624853a9b8bd4789d8b91540b5da69503c99a9596a0a24e4fa3c9d1f64f96682a5c5e8bd5193a2f53e6f8f8fb4147ea0ab12f482a8e262,
  0xd7a51a6cde1a4bd025a8ebd938fe4e9366abecfd0d21ae9137c1441df641ccba1913305fa4dc3cf24b505494d70af16c7b8b655599fb270fb1bd666b9fc9b115,
  0x5fab313658b2c336b292915123056b92714e51a6e0e41c4ec162615ecd2f46aa0a9d7d8258fe415aea707f7d9ae82acc44e1e82bf4274d732c9e369666693e3e,
  0xaf1a75b10a6a93b451474453a7f2c4415324b9a64d94531c914f83dc794fb4c9729c82c9e6e5653a205fad70b16b9451fcb17d8bd96837c15133ed362f68658
    ]) (by decide +kernel))
    (br 104
     (chk 9 4 2 2 5 17 (p512 [
  0xac155594882c24cf47d33958acda423cab1d9612646993299937419754a31d0a256530518e899ee13a4aaacf2cd0765bdfa226ab28d9b41938aa98ecd34e3b35,
  0x9b2baac74828a7c16269b86693a7da0a3f49d53905554fb5286693b5944d4f1faa1a7d570f1eea3286baab33f156414cd2b2cbaae1e88a83338f887a1215cab4,
  0x29e3e7b98e58da70592a9419e4fd6482a1e2a9258890f274de795e99a43ca8c7c928a7638c7399b4a48c7afa6447d0f488c249cda8f52853a6ea50a59b99e8f9,
  0xe4a1b1c4a9176b93ebd96a0a4a4a18832655f93c14bd89847aa3173350595847c148299b2d10f0e74345d2e7d90f559fc7d89b4acfb4b90555c9e3e45d111a4,
  0xab0842a0c45a612a8f1fa58851966915e8bd4ec251112a5e8bd69c5e5a23c93a266f2044ac444092a445435ec5c29e0a0ff2726d115e8fd4ec7cb2b1d572509b,
  0xd26e558b4a54858fa27598284fc5c889569391113e88c5ccf5ea5455c1449e0b1f9691166cac06f428da8f5e96214e8f2c5434a52a49d3717af731c566571713,
  0x1e2545ea3d0b5916b3ec5d216b2304ab11ebd14e8537a460a19596bf4bd17a7ed0c94a16ea20511047bf54382a7296d64be97a81b36ab1f147445a61976f11e5,
  0x28c25e1e8b99a954145944dc9582b5cc7849458bc9d2922e1bcc782a7221ecd94c4c5e8a3a2f2d48ab227ca36680969728d5629d
     ]) (by decide +kernel))
     (br 74
      (chk 9 4 2 2 5 19 (p512 [
  0xb2f5051356ba0f279b8fd1417eb5c9aabc9b29d5625ccf21c4da4f073dc9ba8e55cf7a18b12ad3612f612adfacb0fe5787ea76a1acc6ac8529658cb83a9e1f13,
  0x35949594d53ac108abed0725ee29111eb1829251056b94f3526c415ae29df7276487d8fb25d4e64c9c41e4e7eabc4ea52274fd6ba0ea319af7a093f19ac91ee9,
  0xa7415411aafb03fceca77da972720ed39b92912e9d2048aa3e4399e2f54efb0b1162fd3344ed2e4fa963ecb4dc3c6b8bd274cd4b853c9d5e2432735d4632c7d9,
  0x94e7bb544baae8651c4d64299b55299d9593546583fa9e5a8bd0df63ed3b4cd1f8384a4859db5507275a63548f4252912d6a9569486a95694cb53553a2afb938,
  0xcfb14f4fdaed3a194b17a8a93f2b324355a6fb3f8af4a49f0bdb7cad43129578974facc558fb34c7f5e9fad793c5c53a9ea3a52242cd5666a163aca9efd99852,
  0x3ca35593fa2982d78a890acc8f8e25887da3ec12c7221f6a73dc55b5ee3051eecd28a8fc55932723e35d111af4155821cab2665f9f9592953ed72bda620ec935,
  0x558c244ed2b2c60a504b155c7dae584b112d4b9ee4b4d520caf13e9712ef782a071f1054f91e7d89d5855f092124c9f6ab598d50fb599af41908a2a9c2f4a52,
  0xb320a65d851e1ae7e9671f2bcfb558a3cacfb1f669b3e8b1513a25f221fd3e0f24e52e4d9471f4260e514bd5784edbd45141123595e9fa13560c14bd53941559,
  0x93752962cb2ce0a504acc149bc441fb11b7a72d75589fa6705266854e4cd445927dc7c4d90720ecd658cd3ed071ee9b5994328e52a223fcb5af2119a2867eb2c,
  0x82ac2d713a36905b0a821aea0e456169c1c818ab3ec83b36869a8ab7ec443353612b81a5aa1d5c2c6d73f0af4c
      ]) (by decide +kernel))
      (chk 5 3 2 1 4 12 0xab214b193936bd1054eac6d52060828f2d54e97b614846acd49b7d9fab3 (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_5 : ClosedState 218 (0x12001002000000000000000000000000, 0x2000000000000004100000105ffe000280100100000000000000000) :=
  (br 62
   (br 104
    (chk 8 5 2 2 4 15 (p512 [
  0x293634d4459a6545b68ad88396282b5d1795b4c23e0e4fa0c8282dc14a33f936978e847dee1d90665035a8c309111d9632b69a1e8fc74a8835c1d1f8ec165aa5,
  0xde9d2f505244fe08f2fa2639af4cd51a5c4b60a1f695cb51d314858888f1cc83a1e9120a853789741d2d3ec47c141e53a829bd669f136308d21a9554293244c6,
  0x7a62862bf4fb4b53a23c9d4d84b5f6358f29d37acc2e9622c496a0b0769863b35057d88398958485829f6bd37a8c4e89cc7d1d4ad2d7e8fd4b51d415365e8334,
  0x4ac1963a1069596c3c66bed0520a1832d4e511475
    ]) (by decide +kernel))
    (br 83
     (chk 9 3 2 2 4 18 (p512 [
  0x9b15062f54135452c151315e3ecd74e8d5454a511e9bb5da699a264159634e07254b882a22c528a7ea3625c9141d5f251020f6814449192a742df2582cb5932b,
  0xfb051f61746f8285124b1151d0414682a89e5136282f62a699aafb0f24c94b052c48e94182b14489623ed0557a82516364154196c948dc4e922423fa8afb23e8,
  0x902c527c3e269b25a2754527d5b17d376991722e9bb4c8bc9c8babdf616f6754593bee0e2752d14318d7a8abec7dc1c1064258a94f235e262bd9646c4aaced31,
  0x99e88c6df624240e0e2763e6f13a46d038f9fd921ae7dc7ca08d5909222f6225ee2a47cfb83a07254b88146c7ba0a4760e7db161e28ccf41ca7ace67c6cf7030,
  0x294bf4245aad3928289151fccafb2226f12a4caa27912ac90ca64a058a32c46df6659ef25899dc838fe4f8631ec65a92629bc4ea960a2430720e8f93e3fc9c51,
  0x94e230a3a7962c1c4c8c934cfb8888f21cc24087f13a6aa447d99269ac43ed7b6112e6aa047da3a8a93b119299434d051fdf613efb17a64aa4a48b2b09967f19,
  0x6d921ada72524a1e464903414458b130f6565057d92747d3b15e63952bd354515f63d8fb31952b3929961bd3920a699f640927a0c947d993111f7290d337c744,
  0x127192309028887932682c524e96a3a8d881c7d114
     ]) (by decide +kernel))
     (br 98
      (chk 9 3 2 2 5 16 (p512 [
  0x4c8b2756a699932b578a90e69592aaf16a699f69f37895144653b89d0cd83a2645841a7caf44c632e996b50af92b244c9950e0308bd5e41c954fad4992951e81,
  0xf7511a7110af54b26562644b0e425c144c9443f55288b24548bda8a226f23a5195e79209c4548b334c067073ee7e94ad45a9453e27c9511c92a3a649a7070954,
  0x7dacd32511465790e22c7b478a964882a7ca321c5ea3cde13294d84f216687072888614452aaf35c1be0a4446fa790583a7ca61ae7941435d0782ce47eca43c9,
  0x164af4e84f8f6b5294c91463252a4293a691a69947c4446c6f7b946579491a5511bd3e1bd59214fd10e7914608c453a28cb343d514457a0ba41a7c4b51c88a0a,
  0x5379c974698d723e0a23e2a4b3245163a20c8aa3ab515ec916a9b92a254b2bc8b53ed132095c3fa3e658d85298485264324b557a2c7d8de6996a9f398fd49579,
  0xd53f45a9521a6e22e31f44d798a85aa5
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 21 (p512 [
  0x4490a94a92c57a4ecdda609d1cc4ea5a8f58966274a57eb5c5890e458e2489fa54845a9566c70d54a9524e8d74454a444b35aa5c999fa548b5295664eabd9325,
  0xf70a30512a5acb5962a4bd21647a067bc1cfb59a5d360ee5d444a92c4fd14f4f9624fc9f2c54a7eb1c458de9fa222aa969054cc854a8f0b14754a7ea7442d174,
  0x2d49735e92b3162a195221654ad68a48454a863fad66ecb9687910727d66659bc35d6259a940699091128ace0eb51055197a46d66fb252484bd479022953a4dc,
  0x5fab34b863873958ee3dd5258af4fd1fa9d10b2a48223e2241562a51634f00a438e25145e9c4c783890a74a5244b16b8fd2043ba566b97b2124443c452e41541,
  0x4715049128c338bd414719f93afb1115a8f7528f71c840d13408f790ad51d4155227ea93f9facb1ee4a9228a9aa5e87db54e21952b1dcfe0df070e3054555227,
  0x17271fca935d053f5669da092719995a9e2c4a585a8705116639273dca2c2d6a18f277da3e14b0b50d2b6b9278dacc255ee4794a153212c60a7db2e6e0413fa9,
  0x5223f05354feb320acb7d83faa4872bc8f2950b3eca1893a3721445f64ad0782acd6a2f42056a2f4c649cbd85c1cfd0af5ab2c82b5c5aa0a44429599aea907da,
  0x484914eacca32c5ae2a4b16584c8f263882d732c23dae6595e35ccb3cac54a0aa9f21c455114854a584a95ecfc37a745293a4845794a4e8cb452564e0e305195,
  0x35d66414d3294a1936b558cb4588b169a5a28e52ca449d666ba8a8f7d8fd3ee3e2bc9b8d9031512946e0a668a543dfa334489628f46c818ac4ccea929d837b1c,
  0x47d1b0a58299aa6ca482929414d78fbf43068aa19fa4c9364f8815294128ca56b92b24e4dbeca098307
      ]) (by decide +kernel))
     )
    )
   )
   (br 149
    (br 83
     (chk 9 3 2 2 6 16 (p512 [
  0x290882a8ed1444414fd4a97ab10fd68a2226e55a5562d31623459f1b237210fdb79aa2f5093564e23ccf8da8c45ccf41df665abc688fd455ae838d754cce4b2d,
  0x6f2734ca335ccb6094d35ccba08bd32d055891f45e0e35d1f695270ab2e3498fa13050792ad2a4c8b6a93274cd2ebd1469d08d9a76f49e0a41562a514a7ece5a,
  0xb79472512ac92f3572ad1b34626414849c4d5296429d0992f2a53f5a22958a20ac516262a944158a68a75a62f4558a54da6a4e9a6d120a69b166f1d0d7529962,
  0x996af92d348d8d75599226ca0a23257d8d18f89a91747d565b592c50e2bdac8aca127124e4ce0e6bc960a1a6829c49ac44a092745df6205af2505a48b45462f6,
  0xaf41a7172b3054a97a22a45d153c83fc7e3634cfb57a544152a20a95215fa3c97aa36282c45d829057ea54bd31692255212c44a974a78fb67c6c939662f4c57d,
  0x5a292b1a852a6b2424c14854a2150546c304b193a3690a5446e4a889c5f635cc50e66092efb0974ad055631490a362128da54a9ac90752c147d95645e37259b,
  0xe29511e93a0a4fa9f4529f290e6ab18a254a3146d769a2634cc9a0c5c82996af0629a34f49d3b82c7c4b8f2a28d53051b0e2852a4de425454545
     ]) (by decide +kernel))
     (br 87
      (chk 7 4 2 2 4 16 (p512 [
  0xd91e23d0713938c959c82a8264d3d1d0829f61bede3ee765aa5450636cd28eda33541a4c9c64d1c7da83178f83cd851103c8eda68f1ec4e99a89a0482a2e0ec5,
  0x20e8bbec8b92d4163e47e0e153074fc8f45e4a0a5c6e4e85bed1341493c1c4851b5051733df689a0f2559a5452e2649488c55f62a44a8a34119a4aa049ad443
      ]) (by decide +kernel))
      (br 79
       (chk 8 3 2 2 5 19 (p512 [
  0xa345152d47122ac54084bbf4851a65ab162225cd30d320e5ad12d4c5528794b425d15314812d496a952a3448125a859734e8e23951d6453e965052751c464b17,
  0x6e950dea521620b592964a9d96b5c52852b44c5458cd414b35a8a9314b57d8c518b05092c164e7926eb55190b1c4cb0e2d1059c2e4f252a52f071a26998a3ed6,
  0x478be8b559050e6559a295133558ab4167e2f4a59bc952e0dc1aeb237a22732ac4957a51d342f4e64b8814d61290a75f620ad12a425da25190b4868a222d1526,
  0x1e69654915909451e46f28a9b9cca32cc3452169a941bd7a598f252a760a2547729e17c771cd2a49e124163a8aa2290b4c34d1547dfa828852763aa31370df8f,
  0x1f6b30fb25d7ad110b4557a2748aa9546
       ]) (by decide +kernel))
       (br 98
        (chk 7 3 2 1 3 13 (p512 [
  0x3c6f458ce50ce6ab2a57a3f434ace7e9462c271549675ea548ad2c7ec169a14652d2c52c14a907f51a262960b378e8710311ccdeab28c89a94399164da053ad7,
  0x52b4c4eb24b53346a56a2d546649e4888814152a545115288b44d524fcc91bca9a0834a3c23cf22
        ]) (by decide +kernel))
        (chk 9 5 3 3 6 19 (p512 [
  0x979529933f192a08fd94aa7471592c5a640e3a4b62b4f166414fb46c93acd7a6a8b1518b15ab3c688e2599aa5165a41559a69058ec1c2ada62954683c5e4b49,
  0x1f078b9453f4cd33c255571319b2913582c6c4c90544d4a7e8d3287058389767c7442e0e939ae415614a52e42d571f11e2b252aacfb6bc5da234d2d1a696d7c4,
  0x4bc7d961562c51f151a64151320b851dbf485ab28ad342533f47e2a858fd93d0c28d2754d56a2a6f2d6b90512e859aecb10993ace0e28c52902ab17afb324969,
  0xe3a0b15e94a8f9992525493a3b4511e37cde0e26e84a0a51af59e979696156c939f6cf35c37ab6ab13a2acfb556a6948cbb0a5e3e23c558ab47a3a59b5e2ed10,
  0x33f23a89a0aa50791ce4e4b9bd5633c415aec112a69a0ab11058d9aeb31a67da4e1f67f1ec93a72a59bdaea512747911a79599f87b52aac3685ed664a3f6226a,
  0x54d5f6474fb24a8ec149389b414bd24a95699f6d75289b41cfb414839f6b310a11ebd4760e4759ea308f4ce3a89882cce0ea54b87e9115ea3a8f12a256224e90,
  0x713a588fb34c8886f96a7eab2a57a2f4a97e8a595f33e4ea7c14fd2070724efb2131b599c46793283842c9b5eb3cd7519624144ea0a4751ea36981474193a370,
  0x7f4d30225b05589029d0912c60a7e9b43ec5e96305455ae6996a4149f92f2d65b3c969a68292d529465493f4b4d765881a3ccf22d670709d479a6458fd51a0f1,
  0x2a42c479478fe3ed5fa381fa78259f8558be3fb4d3f9baf4296221064221282af485a2a82e45632d14f5ea
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 98
     (br 142
      (chk 8 3 2 1 5 14 (p512 [
  0x325192a96d30d789a3e69a1e8321e46d0f4c94f41d455494b5520e20f554ca3e929524ead62206f5551f495ee2a45f6baacaac3d0734c1e4cd21d5669b450337,
  0x3d1f072222ad49334d12a25590607c8754dee57c4c5a88f81c1e1e272f769a048b81bd4b0545e3e46e2622e0e179a79fcd72db1f13a548bd42c945388fac8389,
  0xa89a29b0e3290a768a228f10668aa29d87c7c35d059390f8995914a4e9053cb44b54463f430d13787ba4e94a86d3414b54e93f27e57d668a21c68c145294e89c,
  0x10529481a75a2d732cb51a207f68a9caf8796a88a2f132aa4c84ca95a24e8c244453b44
      ]) (by decide +kernel))
      (br 155
       (chk 8 4 2 2 5 16 (p512 [
  0x295721d32408f2d110534a125f509689c53a04daa4d150c4d9a29f20a4d9a2877bc7c8f3ed9a47c8faae689a6f72224453668b5c2e9594e92541552a2a9e9b35,
  0xf752e7ea3888a73ec4da7441d6a6d13a7d96b110f2d14085a63e859af274e468c5d5328a8f963515074164e8dcfe83251022c8e247cbea9c4aa6c42a04518ce4,
  0x2ad7a4ea943fd1c4aa9a35d56429bc2ae165349d7ba2e83688699ccb50a96994e6d0d12a5567daf42aca234d59839923dc9523d369d1ae45cd741ede4ce3e156,
  0x4c88f35c20a9c4a9522a49d289a26f0b527509b0d66823891307183c9d334a673052374516a7dc445157a2f5524c9054e992286d30a7698a72ac8f4149759169,
  0x16d19a
       ]) (by decide +kernel))
       (br 148
        (chk 7 4 2 2 3 12 (p512 [
  0x3578af5ad1ca8951368335329d68cd441d9a0b266c14daa516a4943c9b5f62bd4166a0e3ecd31418f9ae839a67d9e43360eb54a89aa750735ccd10f83abe2681,
  0x41106595244e88fbf54d5b6c27110992a0ad109d3ca92274e2495a21c48b7d0fb388a32a2899c4d15384aa9d665456141cd
        ]) (by decide +kernel))
        (br 154
         (chk 8 5 2 2 6 16 (p512 [
  0xbc3c3de1e828ab68cfc8791e43daa43d054ecce3e7dd0ca08a0bdc57c9ca2a6d1b23d9a689413442c9a2871ee43e36928689fc649eea38fa9caf0fb68b5d3b13,
  0x5252c44652b2329c432902648be9930f88840966836d14aac8f27db453b1f1f620b6d564e22d45d23e9d8891b63559a083ca829d68c9416af78585385a94f3b7,
  0xe21612a5ee6917415e65ad4fbb0b36223356f1c4a699aa929ad50af66a2355526a21644fade20edaac8a9a7887bdcaf2ce92cda0813f6f87b35a243cfb26c605,
  0x33485a96ac99a829ae8a9593550fbf8cda494f27132528a77d9273ed4f5a8ca648cd0cd87992a9264
         ]) (by decide +kernel))
         (br 153
          (chk 6 3 2 2 5 12 (p512 [
  0xeb24e21929d35cbd52e2214a55c2d114fcaa94b072c2f746da241e0b2529a66a068b8ab2aac992a2a534d18895943c938d5acc14c94468209b4fc5488c956b1f,
  0x1413554545c49d076484e9e47
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 17 (p512 [
  0xeca53c9a29d09da08fb3c94a6d0af2369f2a4a7a0e6da68649f7074ead64a0a6b509b439b44ab34b0a8217455a369f66c7c1e52a584fba5b5c7e95e6bc4e2a81,
  0x5660f051e53a0f25d415336109da7ea321cc929b5552da67dc464a7124e47ca08f713ac98fce5fa20ca90ab26495a0bf4aca961fd3f46e8257808d04a215ec93,
  0x5933482c4cfb0fb82c6c4455664c7e72848a31562ace6950ba9946cac8aa9ca7437ab24cc1408facbf4de2e8ab2bcd529d176999220c950a37eb25520fe42506,
  0x2a45494421552bd23e1a2512be4e41d2740c3d698d32bd92133615a9f69d24e1567daf68a41cfb47d3a35cd33de867312a0450940d3a5ea3e23250289931f7e9,
  0x3171ee35d074788746e7e55852aae870511b274a36985594e2ea549dac8bd04a690aa9d214de29e8f4120a55884b4cab9391b275ee29cab8ba0da21f6a5a8695,
  0xc514839bcd2154558c6a6cda41548b6a8b6b5a8fd0d2a29fb474c8379a55916b5664f0732228e692ca6d3a2949dc2d0950c2aca540dae53a0f2746cac8a72acf,
  0x54828fd454d22cd1145676a39114548abee86a710546e82445411fa82d863e83a68878510845e96b47264c98a9a2a6d069234541354acc16722228ac4d07a2c9,
  0x46e0ad19dc7c47cd516d3eec255ccd275336b14e579ae27cfb29cd7b0c544e8992a7222ad1b6888ad4d0f41457c6ef2fd15223c995e93b07a08a7e05110cda0c,
  0x4450f44cf704116464459aadbc53c6c9d88ac2a89a22728a88ad55925a9f7110517b84fec2612c26fb588da9cd78aa7288d04
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 146
      (br 83
       (chk 9 3 2 2 4 20 (p512 [
  0x6df62560b2138a141fe0a11b4264e9a9370534e6e0d259ad2a4c14b19689b1fc6987ba2f6f4b8d19c9118a8d141cb3444fb93cb448962fd073829f669abd2aa5,
  0xab585fa829c4415221a509244e288a54ca9d0b17ea0e7da2a3f57a2f6922c8814e91b45c939a67e89ba9a7f34e364dc15a20de9ac149d28e7e902b11f71111b2,
  0xd53887b15615691425fad115669b5d2a345073262620a717d9094753347c2555669b448da4e8fbec649a61e5a30311f7dc4c93c1d362ac4395689946fd1f6688,
  0x242345212660a58cb51515634cab43855b44e2fd3681c5530524e259969734d5e114348f79ac141e93e2c8fe2acfb888fba3af4c93ca5440cf24b97a558ab414,
  0x2cb3ec4c869a925d1a5412c52232dad54c165a1a42c47393bec5192f052ad7a0f62a10994a370520aa0a868491b40cb148aac45cf768b4dfa0d2911c4a92c4d5,
  0x79133052acac8de2a436a65f6559c434d097db5454820a8
       ]) (by decide +kernel))
       (br 77
        (chk 7 4 2 1 4 13 (p512 [
  0xe9a88f52888a7482a068f46da646c6791ebd0d3589669d2364e902a5969054449747d0b55b4435d56082974549ba7e1aa41526666d96941415fa294cf68a3acb,
  0xea6452a8c4889f559924b848c14c92d60e7da36b30b14e83f93e47b4d050a66f1624fbed7a274c934dfa13a58a4305292fd06f829930711efb46d667111e254d,
  0xbd2a49d27c5594a8a8817e97a7b1fa5
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 18 (p512 [
  0x7d5645d2e1174fb5d432b20c85a36a5c6baad7a9d117699569ca12a489520c531b48ba5cabb68832ac83b4c7bd0c9fa86674b347eb284c9ca1ada9782a965ad1,
  0x8f87229c9dae4e49f63aae8234d05093a3e6f445aeab19e59893a2e8f1168a2c4aea4e51da53907f2d916974166e2cc8f4dcd38d825c7b4a922d755af435d434,
  0x8da7c9528eb2bd0da8ea12a59383dd095292b59a1a6b051111bd7a414a3529056389f40e2eab9b88ba3637a2251a0e25c89a8c25d66b1a6f5982af47e840c5c,
  0xa673f09527d7a2554b171ae8289723c955288594a8f11e52a55470711145c459568ba7c7f23daf43698a31163dd4a12a52a22d74f89f8b88f51af44257a4aa9a,
  0xc28c7655af54d2c52a41c5ececaea66aca9620e77274d54a49c4a94aab27cf74a6864442674f51d7a589570b11f0312e277051e49d28d1e294ab4fc9c2f4a58e,
  0x1324a97e9210536b284e0c34a127bb0a7491214b10829572740d3a4164289b551d13afd1592c52113e45aadae2bd0b7daf566710b333c4fa1659a3d7a559620e,
  0xd4a51ee83a9eb3969ae2c5fa24e6bc1d3a8103aa0d3a589050de88a7c69922ab1614453e41562117111bd56830f71bd561dd074f86f445167da557a08355a748,
  0x7929e83a2a8290741596424915993752e4465c865a2adfab106d104d23c87f2a65a4b56641c55a827d909245670b1fd7a2ac7d9aebd5282cc1d3b1126a59a862,
  0x598a513ab332ca9838bd1dca91aa64b2c53d4932acc548b35e9966ac1e8291084a5cca55a0a5294d8a8bd3ec49e0b075984797505658829974f5ccb341c32ee7,
  0x17b6114b0716a2e8771fe5acb156828fb414ee1e596
        ]) (by decide +kernel))
       )
      )
      (br 104
       (br 154
        (chk 8 3 2 1 5 15 (p512 [
  0x6293593ecaca927da965a898bcc44a7c9d1b0e62653e57c4ba95ef1f10f93a128da3e2cdef1366cdc2daa8a92614f37d8780eccdbe8a5aac3c2653966cb63f1d,
  0x9cc1149acac6733424cc9c97266a49327d92ea52522cc65a7c8f24e4f9669787b349385e555aca5c8b558bec150b51bf65a56496aac970972561ecd3ed3b1f14,
  0xf7668a0aad4b18e7bb353a5bd3f49c33566f74e6360b387b365313236076584f24ba9d2a1359aa09f627ccb27e27d39489170f1434bb355625c4b9570f3ed4a2,
  0x11b49d4d24e15652a930f27f1b21ea7c9d8ecd18e5581db1c
        ]) (by decide +kernel))
        (chk 9 5 3 3 4 16 (p512 [
  0x3a449913283d54488de88932bd292aa897a18970aaab9388123c9f29d36a514326f0a9d8f91b14ea18a5a89919ca530f20a52cdc828a55388294b0f4ba6e271d,
  0x4f4ad54156cdc2a7400aa226c7f5589f7d89c9bc6baae4e3350519b431832724e4dd452ea58fcb46693a1164bac67e23c23cd653a94518a352a75a64145b9388,
  0x278382e97a912c4524de29dee49d755189f57c46dfa46d0b82dbd2716f5245582de6b241430985938fd4bde4d227c87aad9a950995e88115346dfa66d645e9fb,
  0xec75292acd4e8cd27666c1423e1e25d3723d0f5eb4c8792a26f0f5e9a652a0a858cd94d0cb5a1e2f487c143ee6ea7a53855252aa288f3dc9dd0d4f2174929d4b,
  0xa59956bd0df054b820c79244974aa0a1ad5b37af53e11ec735d4649c2ea449927e93c1423e0ad710f4264e4d90f5ea0a9711e8d8c7829029f52858a54a329411,
  0x363759a0c140b2d654382d054921f3993bf4157559c82cd432ad9ac2a949519a7d89124ea7dbcde5d44da4ebd256b34182c7c5892a5598e156996689125423d2,
  0x1c4fb13614e3ed134ccce18f0b09733a871366a94959489514687a376f0a728e4e9997444d7a668fb3
        ]) (by decide +kernel))
       )
       (chk 8 4 2 2 5 15 (p512 [
  0x94a43ed3669c160e11e55c3d05156d77ea9c578cf4d84b95f0f45455a1f2945c55a0a8bbf5962acfd47d17205291b5ae4160e23e5054593becd71826bbf54f13,
  0xe452ca60a49c60a2e4148bacccbb8cb4cda2c1c43ccf96905146bd22a829b5364b4bd24f7326cee4b44dac26d09b82a2ad71415ea5afb8f9271273ddaaa2cb53,
  0x505294e6174f12e3f8b52c5ee67a6d96205293f41ee97559029b6b8b13f4a520515282bd3bc7c9486a9b50b057c9daa7ba5222d624a59ab335e5a12247c7d334,
  0xb4d1b22a1829f5999b272091b32d3c8ba5224e8aaf5056b9dc42ccf878ab534bd6ba6c6787f21d17a7859a0afd1824fd153f69a43d416694c7b90e304e2415fa,
  0x94c3c5789699b2733d0b598a0cd48a
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_0 : ClosedState 218 (0x12001000084000000000000000000000, 0x2000000000000000040040105ffe000040000000000000000000000) :=
  (br 141
   (chk 7 3 1 1 4 14 (p512 [
  0xf03cb366284aac4da858a3352b4288d3153f4dd2b5563aa6814556cd0b32845466f3152e1e4985124d571323e33e6f2b9a8b1c4c488a526d63379293f2ae46d1,
  0x424a0a1f313254913187c74878a7324a229eb243d27350c732557250da4c8a2aca842230f988a70873355664a66519a864c4cf79291350c7c4c51
   ]) (by decide +kernel))
   (br 146
    (chk 9 5 3 3 4 15 (p512 [
  0xdb241cc9b8983f9812ad8da247daeab18eb790eaf938324ab8bb5caf1ae2699ead9522accf93c4e7e35cd2a7a2847d6b9962266badaa132eb2c908b6baae4341,
  0x162a6be9d13f45aadae4fd1f6592b32caf91f49e6613b0940e56d72069f9535ae4e9b20e6590940e56a12126ba4eab9bc8448cab8b8c96b95e4f435e2625d034,
  0x8ed2d3d27b090879fb5e6e40d0944c9ea0689c7c4fe271735e464f484a7a1067343b446b35c899aec9939134c5337baac4fea6638af21d092769631eaa4fc851,
  0xd0384a9e2070998cce6e40c83a26631361fc97588d689a4c889628b4e8d72964d9af531369d27a13685b5d1f5890f37939092bd8ec9226848a5cc51144dae087,
  0xcfd207339e8592cc8ec0c5889163ac24ec453d03e9e9ee31d1f4dd967f4bc8c428c533d1f998ca4cd314267e0f2329fad7b0852d1f6ba630312e3f4cb3f2b222,
  0xf91f4b2750958c0c41ccb31e121949d81cfc4890398a9eada3a6bccc61e0e629ae275098589133cc54d8d71593cb44c595c9c598d631d762bd369591d23ab0c0,
  0x68907849af4b1099e88f2133d3c84
    ]) (by decide +kernel))
    (br 154
     (chk 9 3 2 2 5 18 (p512 [
  0x4c7c93b5d099bc74689ae24ecd8f9133369e2bcd724f130d644d96fd11e4eb359294828479689ae648c51e46b9a2ab1aec93992f2740e6e1a2f74dc54c7e472b,
  0xaca92761e234c531d532a265a2c526869eaa2ac93d5458ed111e4ea9c5451f3dc7ba7ec7bec8e266b8a7d54a114944712d12d2c52433d0d1226acabb4387a4e5,
  0x7b97b0f2389926d278c6c5538c719291b1428b448f98e529a23258b9d0a5a18c7469524199a7f09e3990a124e28881bbf50968aac5595ed745c4c1964f559a1a,
  0x9946b898b3651151274a2994261e4c42889e6f08288ab2c72124ca22b39389baa70f181ac9272750801d2728a8679688932da84d667f41628d10ee9318ca935c,
  0x3232825056d12e4ce14a247c48c8d370f341a18ab49b44d715ec9668689cc6f274c90c793931286791a238a361e176ab236464c4716493c4e8f24fc853dc7968,
  0xda192935c7b99afd54c7c4259230b0965a9e8f93226e3fcc51f05124ce64fecaab26249a3ea16890947cc2ab29bac24fd26d1918399fc264a24268649aaca092,
  0x39976ab2858b410c64f9ae156cd2ed8a7ea64669375048d6ba2c5d9aea712ead8cd49ca74d88b6bb44a21966893755cd75654f4cc8b21e6ba9f4155a4627592c,
  0xc966c9c8750c3264f0b44484c8493a42485925084fd9a45b441cd9a93cdc9d879111949132c6b8
     ]) (by decide +kernel))
     (br 82
      (chk 8 3 2 2 5 14 (p512 [
  0xe3dd3726e7f43c8ed3c4863b4319668cfc43cf740c7b91cfd8e8a145e631f23e1ef3db0a6f2b35d560ec93c5d434ac6888b20693e0ca720a56c50fa8bbf65323,
  0x7e314f241d131e52284868c247995c7543372b6a495b5263a45825d9645c3c9ed3c8e9fab0cfe2621290a4f1d3f43990a3f88763a849091f44d071fe3a7ea5e6,
  0xada528325cada528d23a62cf44f63a1639d1fcfaa1c4c4cd964c58a54d3daa889bf6a21338ed567f1f8790923e1f66289a12fd484068723690a19631214c549e,
  0xa4293b1d613ec4c47e7aa38194689be62998c59fc74fd3ea2f2924e4f6be478d10fe45b15559f8d122698a3acb196898f889b15553f4cb9586d1bdae56c9f916,
  0x24f1d09fa7aa7b2e3a93b1c4da3a7e93d098c75a35911265d0d571f01acc53d8e890d1c9095b6391f1da18ad
      ]) (by decide +kernel))
      (br 66
       (chk 8 5 3 3 6 16 (p512 [
  0x91ae455583cc246545c3288acb4b9232acd70bec510e659aeb10c748cab98a451a35c7ea2f132266bd54371178991335d569592b4e9141ac873792b84a35431d,
  0x5cc517a0d12888a4697b3754cd7aaa7b318f8a19489eaab413444ccf7aac25314a656fd14e5e8539a4bd328a72f438b14f2246d726c9114e8b8bd1b4b3899ae6,
  0xa99451a35c9b11a68c2542079baa1223f754255731344425a228a344da12a194b142851126e559ae2f45127b0f2858b31262c583d1fe6e57d374fccb55c8e263,
  0x89b446b881c1d8e1e4972ae528889fd95414ae432323e6b91364a1e09b5e98eab54ca999638b26620795eaac38b26124c484864bde23133450633269164439c4,
  0x58a3c9d26c4451345a4ed723e0f28b6baac20cbbc192237863a2f310fa488d258b13292832165c3c9ba52
       ]) (by decide +kernel))
       (chk 9 4 3 2 5 17 (p512 [
  0x62a0a868bcf4fd8f88d1fd03958989a246c3d2747626ab1a2d499a2be622baa5cc6ea346d27ec8c2e92726d0e4246f359579583f90ed7a590f49d1d89a8652c5,
  0xaf584d1192a9cc5433d2aa555a21fd4246c74b09428e9033dc8fdbd5640e6f23958d1334415454b07d45e62b0847c4d0641d61504d111f135d51b3d3f439828a,
  0xe475927a89a6e91d0d178faac1c81cc7c5dc4eae10e4d9335d154fd32a8448e0e8985f4dce25f5428d8e8aa99b114c444531a5931939170e6d71931f2a713558,
  0xd378990911355ac30f15141cd7beac32323eb098e89a843fac2c998c9e7a09989b1c9d1c447d1398cdc444d19b98e830266fb2321e9ecde262a33d4fd370cd2e,
  0x866a071713a3356f91c1cbe9532a631d1a918af39d2c22e9fdf55355b34879faa9aee63130a0aad9a6b855b344daa66bc0c55aee631f0cd8f94b89a13370a0aa,
  0xa2b2a599b1d6889b993030fe8190323cfdaf31142445232be879272aca163aa7310c955a1e91cfc8796593a2e649319190950cde2626e4e82297a5155943318f,
  0xc66e2a258c3e6626eab9589926cd7257330f7ae9f5431d2ca4cce24f4b5845a64a79bc1cd74fd331339bcae3b210f24cc3461e99cde3b292ca4a53726f232863,
  0x11f4ac35d6f226c79191310e66a270f2
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_1 : ClosedState 218 (0x100000012001000080000000000000000000000, 0x2000000000000000040000105ffe000004100000000000000000000) :=
  (br 146
   (chk 8 3 2 2 5 14 (p512 [
  0xe93aa31fa166514e932f7a0889c5d3722ea3136f72724e62f1f91b14329136b8899447141c49e26439462ea24a79122baa344d4b3188921c93c4d1f88a758ac9,
  0x5d1144c9383f52341898ca5289151b457a081a2651995a2a50a368af63a45d134eaac6b99649d391ae1e49d1cd2d0e4750935d4649c2257a4453b131ae93d2c5,
  0x4a463a53951a252c4447c9f474a568a8c619322254a6b9212124891b51b457a11b4cd4ad10facb8e9214eb4c529374
   ]) (by decide +kernel))
   (br 154
    (chk 8 5 3 3 4 15 (p512 [
  0xca6e898ab7bc7e46c510a528a7468ab6b891cdc6686b63a6e066df4ceab5648f8fc3c87a571b6888d126544ca53a3e40cc746e46994441331387cdd8a4ada71d,
  0x9bafa53e838d555571f8792709ec451a28d0f1b52722d3b130714685140d3a566ba235771f6484fa8caf34456543afc4cafa8633692b9c3d1b40c4a56187b36a,
  0x11586aa2273f53c4d912819971f044c7e3681d566ed4889264830852670649d4e791944290655d04156a8dd71a389328d5544c93a46d064df1aaa8c35760629c,
  0x14448f371f1a691cac9b9a6d7468469faaaa3699244235432a9234111e11a99245560ba42a4455a96270f13d03ca589a128dc8d9ad129e7b9578f8419389fc6d,
  0xa714ea911e63a46cd3244799291aa655c7c1bd928491e7e9a6d71ae44e1e4b90f63833a446b
    ]) (by decide +kernel))
    (br 142
     (chk 8 3 2 2 6 15 (p512 [
  0xf65267caac4e6f1f132a6a8652d3d49c1c539564e9135799a4dc57c1d131a861444795289ba36cd275128d87859c3d67155acc7cd71652be26c71fb3746e46c5,
  0x89230ae9966e8db447ea42adaa68dacd7b551578f91731e668d842a64a5644bfa7aab1362a2a192c71bfa7a3f4a8a7a7ee64a7be9e4a5a6e30a7b55155338cd4,
  0x4492247d2923f0346d336888ba0691b45af8546a94156cb35c53a354a10acb2acd7266669fb235484455d2654acb234fa35ccd2b22224c9b4cd3291f4f51aa56,
  0x17b6535ccb1f45951f1395592e69dd483a3e9968903225ae35f22224d73c95f41d1f4451722e83a1e88b4c8ba466ba3689162
     ]) (by decide +kernel))
     (chk 9 5 2 2 4 16 (p512 [
  0xb95f43d4f3f443d8a68c7d96ab91852b5da631caab5d4522e2f6264e5518f8ab276c2215611114ebdc4293b33a9884af49d09d84a7293c4e8a14e8f46b15933d,
  0x744b9965ad43585a22bd4f47cd124e52eeb0f6295d7eca4a2a1e4d859d7d4b43d065d91743c5e2eb3343cbaad7514a5618f862a8b1323f2b68828e2e8fa26c56,
  0xa7483a268d2c63e85a2e805529046c6265c5a5556ba71226d162879235fb2987889d7d4f25c2becd2bd962e69388b2ef3aadc3e26c721e6b85793e28a358a7ea,
  0xa4f1f628fd49da23146294a1dc7c52c4c47d8a9d176908bb32c2b6c5b2aab4189b1c19653d34d15058a344c5b08c555626ab23e595273e8ca166792ac2ae2683,
  0x9ad6669a3550512158aaaa8e6f1f5581124dbdd0f55b14a3b2d371966293a26e28955546b2c511268b2d571f1a22ae3e94cae46fd1174ac11b535f5ee93c4c88,
  0xbcada624e136f749c8ac518acb24ea2aaa47abf37089629a30f1519f8a32be4e49e52d7145938c57b8f769cac264a6bdd8a3dd128984d99a52adaa695d43b149,
  0x56c555c8ca086f42b24629961f652314794fd1e106c58d94d29b1b275297b94d29d295650e4dca558853d54c52748325c52b2d661e575554429a262d1e260a36,
  0x955524e89b1448857c9c46c4c42cf32b62d046b9a249d1b50e9e22693aa2c557883a26a1a2ed11f424a36998fac5af94f50d5f6589d1a265d7caf4b86f1aea7a,
  0x912
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_2 : ClosedState 218 (0x4000012001000080040000000000000000000, 0x2000000000000000100000105ffe000004000000000000000000000) :=
  (br 83
   (chk 7 4 2 2 4 13 (p512 [
  0xde7362c1c6baa67bc4e568da8435ec2a0a225e899b5d1364c8c4d8118890250ad4a7a4e7ea3ad328a82a4632517af9611c4a1475118f8509a66f47c8b4cdaeab,
  0x1ae89cac6ba2683a6d1b0a393a66315368d9e4afa661bc79504378fb111458a44b2483851967274cc0
   ]) (by decide +kernel))
   (chk 9 5 3 3 5 24 (p512 [
  0x5e8288b146297a8ec8e3e4450528493a068ec7d6a21cf71ee512151d040b147157b5d5648c2142d6a62ae36a2c9c64ce682102ab18d4257646c5898bd40d2e9b,
  0xc6f2be463dca357d372cc629e449caf5050362b242bc734a5ae0a249955094758aa129e15d39a72c557c8e0e414829051cd1d508bd38b5c284725e95b28451b,
  0x8a28445d5f6ba3a899ee1de2259b155626e8f2acb31de371f1030acaf8298a1cccf20aaf50839a3c82abcf211657c146b21c5ec84de40caf21d21a08a14165a4,
  0xfa812528da845151d44c4488c8d6a2834f1cca50aca872745d129e97cb30a1578a19fb5d5630d2f132164b842c8b3ec149ba85ae2bd032cca3222a097a38a2d,
  0x64258a8ea842bd8184a2eab91b5c5991e1f68248894b5c893151b3c92912644b1431ca937c1d425844595e7d2f4519165068a8db159257c82b14c90d6d79186d,
  0x2a842136124469c860a6f08e9225d1460a4857a10b0534c9616305359e416c6f34cbd82cb4e26246b1c440d048290e49ca3629a6a12cd56146a0b14b320ad314,
  0xd358902a53e9051dc438c94dd2651a8451837c14a193d058a41451064c156227e7926642325027d35848a4214491649f46f458133613e92305474475091f4918,
  0x1b47995923097e8a13248714240e551d12651893b0cd3368939472b4f9021bc90a16c33266e2162d943273f50950493a6e9f92795c843799281b08c394c14698,
  0x57c9d230a2579863dca322d6b1119257a46828c3a0a2281186710819558684a3aa112730e0a62837c9cc352acc9fa16324c39395e30d46244870db171a71d085,
  0x89
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_3 : ClosedState 218 (0x4000012001000080000000000000000000000, 0x2000000000000000100000105ffe000004040000000000000000000) :=
  (br 150
   (chk 8 5 3 3 4 14 (p512 [
  0x356e6e2944b863308cf44696549f68a4255620ebb0e65dd64a9957491532acda26a8697021438a161d9d50cd328c4baac349571b528ab4151b4d943a2c9da2b5,
  0x9c6163ea1ada50e12bd688ac83fd2d06a4b44488fe0aa9168a847ba4eab598d12c5110d658a0a8f10568a22ab6b8d71866b943591aebd90a948ba1219f6f0fec,
  0xb691b3f732a2b4482a7ad7a08d135e232716f1ee6d68a0e1ee82c9d074491b4ca6c52ce247a0a2cabc7e90758a224dd86a28f7296ad937acb0c18e7f61eb255c,
  0x2acd324282a6483aa420cb323da20e655b4512908894cc24b48d7698734b882a9a51a45562ca
   ]) (by decide +kernel))
   (br 85
    (chk 9 5 3 3 5 18 (p512 [
  0xd89b245a26bace3ebd03c9a7276884d9a327a691b15982946b288f4e667272462870349d4f1f1236294b28e4e246a78fc463a14669184279274de0a891e57ab5,
  0xa2a514a8ba254e08da44a5829ae5791b2be2690c9c91bdd3626c89852c15411e64ed135d6608b25c8968a42a521453b5c3dd052958a68a6ca90a30f21d68a444,
  0xaab16231d14a0dea191e91036d660aa593911084c1522d11948290a549c442c85ae22c6b9a290c5d4f282c746c5058a1ae82a44a56892f27282f78992742422d,
  0x812a87a1150935d4e0ee689544dcdd2395b14af8f74dd17c886064f0545c4de2e87688852bc2460a8bb44bb3163e414d1898af6ba95424dcba903aab444c937,
  0x465a161220c8f142699a234516a514a62a15ae6d044c9cdb4d08b26c4393689206518d68993f2ba29e671f35c8fa9e44b03278293f27e99c7cd7aaa95a214ecb,
  0x7a1cd72649b1366b935a2fd08115ea128288cf55d628316c685a42a13454a46c21e2645e7a11252c4c53c7e0a26e6ec59391529c891a49f853e0ad19389b7ba9,
  0x7e64833a9647130c0954a5414c762c9c205966b87742967095083f952a14893d1424191e45abc9b26440916d724e8988a4d15f35e26939591a58a85a0889a3e4,
  0x2b32735c69ac3154441ae91a8aa51358a3295228caf14b6d2
    ]) (by decide +kernel))
    (br 90
     (chk 9 5 3 3 5 17 (p512 [
  0x724e83c269a44c3795e44e3f532bb1114527ca23dc73888d2c53e8b134468c6c889058fa3684a0f3713f9ba37238e88f0a1c1606a2a83270da3490a89c7d7a9b,
  0xcf47d9641d0945d771d19e3de2626e7f1cccf8ea2d1b1a28dc9d0e22caea0b370da871ee4a5534de3a84b2d4aa70c31966e9495e89a460d2c511e40e3e565a32,
  0x812532b0a34393ed162884cdd452568920e9391e5551f23e6ea9b447b8a395b16231d1928899651c8ec1d2731444e0e7b98a7d84865bdc0e73350e9a5dc244e4,
  0x678d30ca69ca499cdc5365254d374cf232b5092733c12e6d28e2e828a596d1b58e4ea50d66794544840975421a65d065984daa52ecb147a1c4dccb1f44da2175,
  0x78488b579f68a53c8928ccb0814f9430718652e4e455278f996af6288312e6d0ba5090a26a1da34d1123c94641c8dc4c449ee899472752af4329163992647952,
  0xe50b14297533dd294e5158990352d156184fd4258b3e1222aa9a43132aa53e6ea5b0c4091f11ae89313e51d0511629f450937ac883d4ca5ca483cde1212e26e9,
  0x454a9c4c42d1393b441a53
     ]) (by decide +kernel))
     (br 94
      (chk 8 3 2 1 4 17 (p512 [
  0x963528a369b450731483922c9083ac99e69a261232445847a44a526e0ad14bcdc1e54744dae4b94e6290545e6e4763635e3e4dc51606d726d072cd1b3298f23,
  0xa6719088da5669599a0b443cac6d711b316069b09b3167eb1a36c92168892251a0ed313dac9a6b4a964e08f46d2226d12d10a368b4e3a4849104f90651a46b2b,
  0x2182a3c1cd4123d2214b474fd4126cde42d0645da6264a50a540e4e83112b0b258b1b282c714a649594fd0b82882c0e7a22e82d2cb6a8b2b1169b12b4291727d,
  0x3898ad702153e579e5216b912d325c2bc6b98b4b282b0cfe262bca73c8852264214b21035909c4b08a525c997baa6264a59eb45a6216892643e9c441504295af,
  0x14e57961
      ]) (by decide +kernel))
      (br 82
       (chk 9 4 2 2 5 17 (p512 [
  0x34dcb498f818e905898638e6a144490a268ea22a298490a22399acfa24f031fc4098e50d1319cdb3d12741c8f698c74dd090c7acc9e0a49e2e41d1f91c75a297,
  0x14f244c83cdd1b4183eb1c8eb45a623a83a26cb31465acc8498a9a9fa9eca49989b4ae133746d4225262a3aa2c0d152529b92982995af2326e456127e8f74152,
  0x8969885c2442d09828c57ec0c35d097eb4c81c8440dae8f91d3158f330fe6b909859031ccc5959a64dc9c2df05425394cda31b50cdc8488dc753d44da2488893,
  0x2228f07f1855351642d746cfad30aca7b0346c26c76184cf27689523ea421a31b18a68a0f3f425061af61484c53c8659a3611e521448a32c53d22284a0e7d3f4,
  0xd8a8d9f450d1e538c79ea361151b27a8f29c1ad1e53aaa8758e3a14f41d8e4fe531d45421d1e4fb5c23d0e588b1d2e52d146d4220f09345122c42bd0e4593ec7,
  0x249da31b20e41cc535c4e6b233a536150884ca463922599751d1b418e06ad99631ebe4ae966f2528368cf43f8de8da3a890de2bca921450b0e5221289b2d8e35,
  0x474dec2a86d123ecab0a204733dccea1a84474676893f0e4659666516691508cb314f2c714247d27338d710249d0ec28cb35ccea17eab3612c
       ]) (by decide +kernel))
       (chk 9 4 3 2 6 15 (p512 [
  0x1a841cd469e93d3f96d44a8ac914b1ac87508c323ab2cac64cf48713235d4264d2cfe47444942649cd462370963c9c638a14ad118e992a2881a66a16bc8e6ec5,
  0x7aac83929d41159424bb614794d8da8592424d122441cc784a3a8da84c951646216d74251d11d8fa248d90e4758e2368740c95b5cfe0af3f35c399fc6ba3b1f5,
  0x94bf468a0e13d8f1d0c326caa849138ec6c63955a09027d4c81f8e63b24c7d1e44d91f238f747d4229a8e9550941c6d121f443859c9d07a0a229b28c5d1137ea,
  0x508a2a3cc71431d42596891274257632c93d05036392731caf8d8872051d18e9350e5231c8326c93518c715e6b8e25108f6ba04a094e873f9134a48123c84941,
  0xa3e918414a36ba4e49e133713f2950840a855205ea126ea2b4562a70552c509689525059223b3746c65a3ac71ae35c9b9b99281508c74749b42646b310920691,
  0x22b681a85222c4a092284a84819628f43b4421c7907395a8d42649274fe8226e4ac81c8a841f54251d06a63268a0cea154b5c4c851b5c6b9a30344cf750a6c82,
  0x20aa91529f25c244878e8919fe2684a844dd4269a8a4255934d45618d
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_4 : ClosedState 218 (0x12001000080100000000000000000000, 0x2000000000000000104000105ffe000004000000000000000000000) :=
  (br 78
   (chk 7 3 2 2 5 13 (p512 [
  0x75b49c9099aa7a26c732bcc627a5540c4e5612795a27351fa10f9eca6da4f6b2558f8a726c4f5025b5371f2364d95729cfd4098f1315e2293729cee40cae3ac5,
  0xa6265595e113054d44de0b1f15f2be571345dfad7246c0884a972745d299e93945d794f49ec8c82c6c87a0b29038db4a784cd62640c499747928c4267aa6a530,
  0x3047d2274129c8e82970993a472b9b94e19b2c66f274
   ]) (by decide +kernel))
   (br 62
    (chk 8 4 2 2 4 17 (p512 [
  0xcc974d8af25d028dc3e26a525a4e484c752d9b913206522152d4e515aa894dc44ad1b4da0e4ae132d040cac6521d1f26e6e41d1f416528dc743061e82c4da2b5,
  0x2e812ab1b9587f304659863c982731a27e94e1fc9732ca48e966689ae8146e3e1fb1d49d1b0b3638d7578c73f92e8dc149388ad753d9498f231a218e9729d961,
  0x2915ec7122299524aca99498e4fca91dcc73fc4c56d368fa271b82a3432cd7698cb5393631c810976599465a9e0a2520ff378eb44a70fe8e9fa53c7f94994659,
  0x44c65a082d5567284b4469905cc8aace4cad723a44cd78a8328e61952228c833fb44cb0a368996197498ec7c65c1c4f9a2102d12447f32c67abe3e4ac7783953,
  0x11d18f1318e
    ]) (by decide +kernel))
    (br 90
     (chk 8 3 2 2 4 12 (p512 [
  0x2c1c94c7e3a4dc54d0b425373054a08f85c9d094db465b2b20a5b58a83929689374a41e9534a4814cd542e88a9b90f06a5d40b149b93694b4454e1e67c6e3b13,
  0x940c32ec14a3a6b14a79391543cc514fa4955688cb62ca434597370c532a2a9b8ec7c8da82838a728d073464e0795d4e65d53460a6c93a069f93f4dd964dd296,
  0x2834d1528b9172a4a5aa68b946d16989bb2d092ed4f1d11d425a2aa9170268b93ed19bcb49692da9ac21755d6290525a82d6cc1a792d2
     ]) (by decide +kernel))
     (br 82
      (chk 9 5 3 2 4 18 (p512 [
  0xb23b238f8d70fed11ae7ea7a8a9a3531621fdaf370feb31595260b1b9690949c9b8d348e868bc74689672d838d1b14d73dd2326e599378ea37591fa9bc5e272b,
  0x9d8a5984a67246b46271b047c15239e82e9330545cb18e88f27e48e6f0311e91a0aaf0b6599fc4f62a82c85ae30c5e63ac595e599966baacaba9e7ba432918b1,
  0x1873d659af2102240a52d18e9571ee174853090547686d129d1a31c65c3c6b98b3748c638872ce1e0fe6ba65099ba479b7e8fd4849707bcf5fb238bc4c93882c,
  0x35cc58a9234a42ada26bc9d0909141cd79ba866d0b3425964b97448e1e84a4e94b142e8ab23d962adaf159e8b34a5054dc8a90f339ee990ab32d29878775da9c,
  0xca4aaa2ec9ba19498bc744f6868ba3a87b1652106d10d64dc7461b14a74792d48468a972709129cd36586b29d664dc74638fec59bc1c4e55582a12a4a5290935,
  0xe136d13144f60a68c9f629aec12d68587f62cfe6e26cd72ae5a1ee968c2d159c9c6998a2965d85fa1a2f1d23a93c149394b32cb38ecb58e244a79af2d29e6bd0,
  0xcaaa27258c3c4da5da27b89b4f55b2724bb44c12cd866bcb4969052aa35ccb8a9231d558ab4b50f47830b5c8b9226bc7652af0c34cca7629a25645da9c832be1,
  0x2d71a26597f2ee873311e9494306155936d132e3b0f1ae46865c3d174e63a475fa4f5331af053f67e628c3474ab60cdc305a259905659ee3f66e2047f6bc8ca,
  0x12913f50e531d1
      ]) (by decide +kernel))
      (br 70
       (chk 8 3 2 2 5 15 (p512 [
  0xeabc14d2b62c542ada23b9ae8708568a2a9b41e1246cfd4adb11a26b8d135f629929c629a253d0c4da4ca945e3a0d14f4cb9bcd51510b1b09350da29ec152313,
  0x8e87a4e6bb452209b95cdca71439594e8bc758b07087a364ca86d132d15b6887264595545124d177e90f4a53d28295a0a9eb143f822b44ab51b5c628c533a2e7,
  0x8eb45222924151548c9c29c7f17d4632d223dcb11aea34d8b128d5f1d0854d9227ba2e17457a8daf097e828daf053dc519a294cf4519ee82c758b2b0d19594e1,
  0x3dd365195e8bb14304a3456da32cab0fe40a8e3a18228daf6d32c25aa3689971d4d8b09ee73214428fe51956d784847956d75794d52484927426da4267a49d1f,
  0xd70a7aa935689af1d051d253d9a8d78aa44264ab345ae35c29e92aa9719eca4689969994f378e877156a71571d0ca94956d748c143450e7b887
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 17 (p512 [
  0x48f744ca39c8a341451c7d07a6894d84ab4ccb8b248fa2693d067a3f646af1278d8a347d079492946d5e4fd574cd1b1335bc9f6889383c9e6e26f6f91c7656c5,
  0x8630c2d2e8ab4a45653593a528bcdcc914683a2664d061218251a5305146c911393a2f37b6cf44294628cfe29e856194b08261db49ba375993d3422727a09159,
  0x14f2747c1463c7493836a7b278289349c9b4263b3726e4fc82a9e3a36a9ac0ca60e18251c15392829c9154e5366193920db4cc87f28daf0907f40daf291ae8a9,
  0x14f303654e5fa9e89ec163e8b9099189398e6d9a89b47c4d94e61c3e3b370c74fca7a7f37a08c718e93564f78ec6cb6a2e10f2bcc70949e7a43d1b8eca62649c,
  0x3b2cbb918993dd172be3a16d82a2a9cbf53d93b1c93aba9e857c9d17638aecd493a7b15a9882df5538ea0419384a739b7ea7a4d5592ae3e2ad1f8b8ab1c63a8f,
  0xc2a685b354e66f59938812650f27a579764dd4c3049b28e0a8bcdc93a7ea190f4167a51ca41d932a18a7b7a6f238e828bf53d29249d237ea7a554fd4f6a66d04,
  0x9c91c5c6bd56270909bcf60a4550556c82414f756482d6e9e0fe57c1487156208baa36b8ab3047f2bc8aa9a1864cc14a33deda550455573d36820e3655c169a2,
  0x6c55626cb24e999a6d708720555a7912959361335547d136bc749e86526e8bcf62647d491873f34dae4ad132268d99d1768a443f95554cab6b8d73445251bcd9,
  0x25682a3ec32
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m2_sub_5 : ClosedState 218 (0x12001000080000000000000000000000, 0x2000000000000000104000105ffe000004100000000000000000000) :=
  (br 68
   (br 98
    (br 65
     (chk 8 3 2 2 4 15 (p512 [
  0x95ef1335c8f9af0514a871265d4082350e24e46ab63abc5586750e3a156af93a361574321c6f07322da2a52bc5595e52a348d9569b90e9b0d626509bca4e270f,
  0x772f8decd22ce6234c924cab2d4da810874fc6f55b1c8f845cd749e2228c4c4751b88a2a1be4f1f11a5e951369c556123888c31f17a36c4c519c4e63352308d2,
  0xa58f9154fc6c518fe8188b26d567b91f44c4fb0c89a3e9b8d95c1c4fd2065f8f91f40d2b21495a3e88a2cde17b052d495a3ea32ac9ba94fe730ce4144f975160,
  0xbe8fa8d330de3fa2c8f99b03146459ae9388b378fd47c8d2f891c44feab0d1528632f86d19a492ac55a1c
     ]) (by decide +kernel))
     (br 143
      (chk 8 3 2 2 6 14 (p512 [
  0x9b5888ab335226acc1429b05325118da1f511aeaca4e4ee0539a0843ca349d564db463a475038b9395051122282d8c43da288c7421ce72704618d034da8e6737,
  0xc60a3f4ada069b275921a2998cda0c14c928264c551a1fc2266695f5f43eb681a6c819325793a8f5a87110e1c487478be59c4d571b0659aa729e92731b351a33,
  0x151cc5d9fa8ad4e263dc7143c9aa2a511ae8515e52c164e22c4ea3a939dc45c4d462eca31cc9ca2a9989b2cede4cea68bc74d7136598fd28c9d0eab089d7d0f1,
  0x4fcf722c87a4e8d1e4c9b0a3c415362b705234e24f6269d068aec8b216994795e519134ead417ec3231fa3c9ee3dc795bd5357879415364148b6b9551fabb215,
  0x234a517a0c443a270f4d94a
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 20 (p512 [
  0xf82861d84208fa13b955b6233d649130fa205619ca830542432c6b4fd2763aa6828813466f1d0f78ea13450fac94683363a992749bb4448ec26d1a288a2d6b07,
  0x7f35c52adea32be0aab0f2518ab1cca389b244d8cd27626b593891a6c669c48d87d64866cd51d5a93f91c4def2b0d18e8a8cf5410fe45951475414e8f722d1e6,
  0x370c9a293a4266f3f53e4650c8aa222be26c934451992918c98aa368d226b58b868a273714628c668d282b09a26f0529fca34685b66a9ec4c9ea6b49a0852a9a,
  0xd642be4e87a4d5660c8f31d0f18e87d942361f473568798e7f9bc6c44da2a0851a27114559208b9bcfc6f2bc9fb2d5623b032ad3332482a66af20a6491aa3389,
  0xd02346221a24cc3d15468d1222f74dd174556b1d15387a0a648c93de7263882a96b53264e344b55151541426e1e4998f3513664c9d1a2124393b3524e6894f63,
  0xea8231e7a9d91cd421c88a94993590a6b91e1567f42d661fd86518ab28d2643ca34d8a79469fa72ab26e46459098bcdc878ab1563cc3da2191a895182aaa4eaa,
  0xfaa4a7a3f557418a855d06725b523139146dac9889395c60b270b3b58d12a70f416722ac6d3450a5b49d8884395e4e61e59aad8e2ad4528a1969cd04d163a34b,
  0x28309234a52131510f7e8f24693f8ab1c13f55bf62284a2b45051325fa4699a828d78aa0429f3d88a1282a744f4aba089f9
      ]) (by decide +kernel))
     )
    )
    (br 158
     (chk 9 4 2 2 4 16 (p512 [
  0x75e8aa48c274d64193727122a08712453a40acccb82866c3cc928248c14c720a23906919a6d712e48b2d0a2051d29c359364dd970f34c2ccd7408b348c154b07,
  0x29134b43451e40c146697ac9127689aeab958a524e58c66c0d973719a528bd264a568a3c5282a916a53f5a26baae3e42491204ab4eacc46aaa27496a8a4eacca,
  0x3623a2adaebd21e7b9a26ba945591e32cfe6b8d151a354e0d66698681244648de8b4ec4c1fc8f1a30f52865b34d121e47a952235d7a35c55903231a25ea2b1d8,
  0x8c951b5c558d72bd7a65c141751d335a23f51d8ba12a54688d21e55a94cd11a6488b558ded747887956a5244c90da8d067d150f50d1f2ace64088d20cab52b45,
  0x5050c982a4655a042ae0a8ba453b1f28a10a97668ab15e4cb5d7a35c64a8ccb2bd2230cab0fd47cf755855a060acb0faa295640b454a43c39b2cab324bd15e55,
  0xd9b8489ae2bc8b29e2a32af4fd32c22d7a8555822da22bca321dae35e4e35e42ab0cb29e0a87a428f20a4689b20a35d46ab235a230d334748d2ad0f65cdd4a4d,
  0x164ec267eab0d31a7453f84cc14fd3351e408bd558b0a6f051148299a8d1ae4264eab52b446591a43c4295982a5ad13251e6b8991039ab344d59a82a34b5aaab,
  0x11728e8bc549b8e626af45ea7432d458aa073f2828a94a8ec1442a228aa0ac926e9fc8c69abe222a092c651aca38baae3242fa6e53af64e23b331
     ]) (by decide +kernel))
     (chk 9 4 3 2 6 16 (p512 [
  0x14fb0f1354259a8e94387a362624f2d4744b6a68291d2f52d9b9494ce36b51394456a41523518fe8d10e20a43985173f9224584e66681c751325b2751aae3ea5,
  0x7542511968cd8e88f8588ec9e6ab51ae8d93793a170527223cba8e8d388a343993f34ca39bc8c9392d35d468baae5605a99d439aa72cd1f51d0ce8292349e864,
  0x8987934d1e4b8831bce64ad1f55c157a9110e419a67b91d828a291eb523b050e6833590f4145aa6e53a1f1d0e723458b5416161cc2f9066588a439ac82c2d1a1,
  0x14f4760a1952e990f72228d1453653ad51e26d1313653c3c4152746a648990349d134d94eb58d8bd1135aa6c154691148d8e9368755c7c4790a5188534859906,
  0xa66a649aad45eaac5ac3c91a1e43cb5a8c7459cd77e8e249d0f2ad1b4c96b0546c4c28ca75a84d8ca8d196970ca0ee8b42d4182af4669354da26b59b8b0c1465,
  0x157ad716a9b55cac3e93628a39a370520a41c3d9a55873137a0c150f065a2aac66905b389b3ec6c33d0f46d5182c757a18d5d6830506bb3a873513987c756a26,
  0xe84bcb48f1119699b0911e2372d5164e9b11e39a9e19a968d7274dcd56a1fc9b13e8b26453ad481c8c328fd2d4998289f3ca5c46d1a3347d26d6aa38e90528c4,
  0xd4111a2ad46535e5a2f45e8cacd0d6a38e8652048f28ad71414ca1e0a8d1ae6690a69846c85a0c9c96c8e0a29ccd21288a2e8f19a21536539cc49d9a849a71b5,
  0x4ba3b0520c4150f1a6d74251ebd13723c816688317ca2a6f095194e20537216a323ca743a
     ]) (by decide +kernel))
    )
   )
   (br 98
    (br 149
     (chk 9 4 2 2 5 17 (p512 [
  0xd082b369e2931b23c82aae4e8ea343ea3abd182a520aa0a763e13b091134ea530551444d6b1d8391d35d131156b9ee2060f45109389364f6269d13a38ca646af,
  0x1e972727a5193a04259a3ec55272f49db09c4c182864d250532e825e49d11b88902c923613a5e902ab288d7aad05051af29898a0d84c30b0c159b4f28282c9d1,
  0x2d6da09dae89d7ca0a0a5aa266b86894a89a3c6f398a544def4f13a52893559925a8d720c771bd467bcfc1073749a2a8d84990260a0d6a9f153afa7e5857f49c,
  0x9575fd6519a4ec4e6aa2851c4484db54941e3ab59b8713dc23ce7130735e966a31464153589a0f3729a9ca2b491172350242682426a33d648f75854317f5aa0a,
  0xe89905425573da08c0a0c6f4fc9e9e41e53a52d64425139ed5c85aca9aa3a9cd3c8393b4d14a26e266b87f3991335e9e4f493215499caac5361634561c6a129c,
  0x47137a751b5389fc7c9aa3a53a731b4196114aa70e76d146d714e6badb1f55939898a4d954d2fe47d095396d89c154519a4e805a349d5a8b6d9d3355cd42754,
  0x9a61993411412060a414a361ad6b20ab8d8feaba660de7f5bd574cd866bc14a0bde9e1c4b3274c09fb298e84da9f6f35cbf9ae8ea752991c7c20e9db09028d82,
  0x1123c7f4559213b093443c992a3918771c493116a355866c4dee26f1d44d6123b4523a82ca60e1a28d2ad33226f72670752cfc2ae0aa08d730cbd2fe9d13ac91,
  0x9ba4626e274f305325461ae89aae8aa36a38b91328a5a9a282d3c9f7b9fc4753d819457b840e967bc756a3dd924760a2d50599c1c4ea2a8987126d371f513469,
  0x137297174cc504b554e2699d3c5aa2e2aca5a6f036b8a4afef789a3c918b58b923246a34cdae9f296
     ]) (by decide +kernel))
     (br 143
      (br 141
       (chk 7 4 2 2 5 13 (p512 [
  0x3a26cd2766a204c115660c9c66a26ac96630d3b35b69270a7a7c156da6d04b6a4e1869a58569664c913a66c4c5ad9a4ed8cb5a9466adaa093b599a8cd7ea7337,
  0x76b3350c1d792744d4db992949d573f0cd2ed3f8286693b139aa230f27f392729a93913b354db248aa1e56d8664cccad97a93949324ab18689ce461cce2a4e89,
  0xb6a2a29b6d93855b349d898b52
       ]) (by decide +kernel))
       (br 155
        (chk 8 3 2 2 4 15 (p512 [
  0x51a31d5a96b20a8793b0b4fc9c8e8b516a6495687888c0ab31d335418288299b1d8793981841aac40eaab0903c5ad69b5193d52482dac829039c91d5aaae4f33,
  0x564db4487dadfa13d65c3e273f0ab5290a4e89ea735981a8cb5a82146854da161dd031a2b0c2c43d133c9461660a9b3984e94b0532460992a32e8d1292c2ac33,
  0x3a6496ac313656d6bb0a226657130488b353d8e868aaccb2d69b2d6c189860e05554f4cda0c3c9e8b1b35594e53daea2e1a2b9a7b1d878d7264c147445993171,
  0x584d126d3daec1409ea06baaba2f63949579ab344c9
        ]) (by decide +kernel))
        (chk 9 4 3 2 6 19 (p512 [
  0x39c481a4e53ca7c9e7a11f6f9f927a1aae0a3353d13a5996d3347d9ec4d4d19ab690f2ae7aa6c9d39a08a7cf5350fa9ab349e8faa8a6a26c736bc0c9ebf64729,
  0x3b8517b32e7a669f626304d107d32a6493ad489a74524b647a34b09a260a9c608bb49e2651d1353c60cd6b621cb353dcca793eaa90fa885b60a0c2e6d78193f9,
  0x1fa7328e4e6193d8ea6d4e222b69644d4fd474b35389857aad0b13dbfc148996135d572338a74b095b526de288fa0cd30ec7612a6c119ad19e82711a5a94a305,
  0x866ad55e7b838db4a782c9c4395e5e8f7215171327a44c8ba1871076a1dbe0b1d55a3c42e6a7e8cd889824442c3279ad050fb684f4b31d35c558c18ea228b20a,
  0xc64d666a43cc9998a72929b2270b9389e99abb1f4af29459a6e3a49ca51021763fc9d325ec14c9105939928d19a30c9bac95e26e4eb5b09052868bd3ca899287,
  0x694639b5c458d1aca864f62e22d67139189b272888c220ca7adb3d3dc88a171334a34bd0411667aa49491066a8517a3ba8c9396699a0aac8a88d6485121e8ac4,
  0xd4538b34cc9c8a845dbcbd2363a93cce0a26d921364cb344d6a7131064dc14c95a843a0c2d95e9b116b31ee344b51e471216b2665514568622d032cc9bb7c744,
  0x9e3449e99a46a9445abc7ba6e3a15ecd93868cf468cd453e6a7ea4e8ad4e261dc9b20ca71ef331ee45a268d0c1a7aba854391314a35edf1d534b6a2a546266bc,
  0x226b50fa8d15b3251a9b09b1dca7216832d61e9911d334f2469eea527aae8779984da6457cce
        ]) (by decide +kernel))
       )
      )
      (br 131
       (chk 8 5 3 3 4 18 (p512 [
  0xaad63aa2859a861dd33585273e87d4cd2752c16464fd472e2609e449ec2b8a9e8d0b0d761e5c56193c8c204c156e1e49e47370cb53d272ed5356e1e91d067b29,
  0x347107f28cfa999bc654c84c8fb6d2b6b1d856a0e253c9ccd4e93349c26f5d939271c61e5b14a669768f468bb3029f97693a72344609a3378999b0f226b3937a,
  0x8ed169a4dc8f44c3051a82c750910963a46a2aec26f054ca1222679b2d2c4ea12c99ec9c19a6b993234267a828136c15366e388bb9cc154593ccc12435409823,
  0x56d1d345170f782a3a9d1ef459c89ec0e6e3de8323216bd976564a88b5416da9b2ee3a4757923ab5a283caf45e90416d324da727da090f4e487a0a2d6965dc74,
  0x50c9314ea53051b0f2d4286b2ab69e9e539047aab3d21ca58898268a3444eaab515b52e234d879473714f8791d44cf7468c2abb0f0f3034e96b40d795868a
       ]) (by decide +kernel))
       (br 148
        (chk 8 5 3 2 4 18 (p512 [
  0x296b278dd3ca488221f1d2748d3894f14ca4d05028f14a14cbb61881479825951b2ccbb2a659c3c39a3e4e9b29245882aa97132629a8a8d2767a2752742d36af,
  0x54aea8b3d91816a8b2eee63791b0f49d4e041498df0f19a5ccbba591a85c9c49e7a8ec5d5630a658d1304fb0f45c42cd7275289cc753528a61cf53a5a48d4748,
  0x8eb44adcf430d3a21c9d5291b850821324ea1ccd9ea4c32d1b4c96a468811bd4a30d3a7d18e4588b24c6f07f659f48d878815aa2e24f495
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 17 (p512 [
  0x3882a8b41b2a3b4f9b8d5a3a295652cd055567217655e166a5a48d49c3c2cd7b278d151ca32ee7f2709ac3d76459ee8f0fa0c19cc3d2746902205794eabd371b,
  0xcd7bb466a4fc9fb444553941d3c5193a20b2413227a98653467eb527e41515a7a82665a2ab938a0cfd0f145334b59fa1f6515187a4ec7abed117358e82af90fa,
  0x115e8f728d662bc66a6a9ca8f4514950ef69b95659c9c59c3e462bd3f0ce578e6304b34d6a632d659bc3e3a9b19229e68c7555878a0c1482aab0f9f90f151878,
  0x13d3046587c742949398e53a78a8a8263aad379ec8d3b35137514e659c9ad4d154153d10687cdcda2bc27c3c7e90ac941537408852650526e3998455b449ed45,
  0xc9f9114e493b6a9243c8d23c54511209a293a7b344694aa49b459868a4d595ad8f3d9381926546885b459a1a2ab9ec9c68c766e4449e86d32966ab0b31c69f0b,
  0xe514558cb53d8efd18eb3a7f2791cdc4e44553da4ad2c16055118e9387941212d15cc454832967e57b1c9fd14378499770f4258ea2d3e465b45294e57a0432b1,
  0xba5eadaa4aae2a2468b9242b28b925561466b23d76c722b4528a7d9ec9ca79569c93f53c9cb0aa7a93657e8cd34539a294152e7a21e52916d1093a59973d8ea2,
  0xaaf32c722a7ed169e53d410a723a87a727e8bd561254531d173d4ec8c3455684a921a2ab325499c96d53d39828c92466496b11a29412f4b3176c72d75328aaca,
  0x14a3e95b23e5c2ec8b689054f50fb993d0be872947dcccfc2fabd8e23aa5bdd1514a638cb55cfc8babe8a22c9eacd17312a1a8222a711f4a59f8fd8b88321e84,
  0x6393d55994a78c154e7a68a345c55110349bec1418268d258f2761eb52be0930f45da22830f2bcd74fd179e95b
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 143
     (br 85
      (chk 8 4 2 2 5 16 (p512 [
  0x52964e3345059b0f294468fe52c9c528a31b89a64a78474794e468412cccb10e8f5293d4144d564668c2529494feff2714b1d9a8a31bdae19aa54b4fd2f43a91,
  0xfe4ba948b878bd20ab506b25ec651afea59383ba348b8dc4c23a2e4d44dd052f8e677b19050fe119dcb329c9b0b3529372b194a38e859a2dae26ecd28c651fb0,
  0x4a23c39a9c81a0b2b4dc74266a545b5c1cd4f8290226c8f0468d68f6690f7f5a9615bca74b451d24304e69ccf4524a71ad6b7f52c9c5e88120aafa341cd0e46a,
  0x9b1c482929445354b49aa7b39528bd5ad8c9988d66517ad8e218438c3d17a4d3c4788197d6a14eb54382491b053342d555acc4445d9b3910553a22baa733d28d,
  0x27288a9496a6ab50395297a
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 18 (p512 [
  0xd59659a068b9b8b320a669772733a49cb382c4c40d3f22c914acfa5992b4dc765214cbb8e67f1056696296b0c414e29bc9c659052c47f9b8a52d52b94c751e97,
  0x53f5171d44d1a415035a859a26a7b34d720689851a5b052c689a6d9a8d1133058553e0a96ad6532309b2ce1e4b56a414b516a599327f40c6086340ce69b1022,
  0x4d22f390c1a489ba8cbbbfc9e5a1170f293291973711e9494e9b8e96353c7f136c28cb270cd87c766a11624e734d9293ec1460af31d89ad43f5168190332c8b1,
  0xd1b4a60b134687f2268e84dc4d1d60a34478ee4f966cd9a8772f443966a72442528b8ea4e669368d52c3c2052728d9a29f615d527616525649b1852cab241eab,
  0x8cd26c3f9f532334c31f53e334bd1f5224dcaa92341474651329eaaabd13d9b8fd88a14f227c42a6c4ca0a4dd3c6693f4f44d99626d3f3782c749ba532708b64,
  0x347f8dab68e91bb1a7e6f0afa17274fd36659468da353f3713546d270ff37668bd42a3a24e66916a514a3e97a910fd81a3aa7a64de1963fb34bb26f1d46a3c5e,
  0x26459f51b290cd22d325390a2f4cd26ce630442af48591d69cba22ce6990ba26c7d39a94de42c89a3a8b1332066b9232739a6d1a2b303658abb3439af455cc33,
  0xacae6cd49c2459a294cd22660dccde44ccd46cd4898c344c8f412aa4754f44ca7528cf14f6714666a
      ]) (by decide +kernel))
     )
     (br 149
      (br 85
       (chk 7 4 2 1 4 15 (p512 [
  0x59f9054d4a514b391ce7b27088ad49947a725989720abd2352239884909445032fa168f2cd4a226a51cd4e20aa5c75112968619a65286b52864799a59a962e7f,
  0x1b829227334ece598912822d491829a7030ca5aa5d1e102b537853888a34991a7673596620d1e5f20a51a166f528cd141b39ae5bd2635ec3052928da2745216a,
  0x234a7294334bd478de8b28c9696a334d3a791f1720a668595
       ]) (by decide +kernel))
       (chk 9 4 2 2 6 18 (p512 [
  0x5a84a0e4eb58b89f99e7d1ad29082a3b373e93635ad4b389a5c42517a2a6e1368ea06fe50d794a440a5240d36d79f89faaed74e4fd45ebe25ad74a53722e9f23,
  0xfb2716acf88a8a4144d89f969a6444655acdcafd4c4dce68193754c5191e5996b6f21293939870716a32b3e3a40c5ab3d339489f41ccb17a16ccb1ad4b2d1062,
  0x52537828b5556231b968a5a26cd4b482b5d3712d5a8cd52d591332d82c9c69c766a11eaac7489837cdd451828ea7e4e7bc167aa526e4de5a2cd539a85bd53969,
  0x4cc3056b171655156a82c9e3a23689a130510544d8235e231d468b52c4cd41482a645ace4a59023791e49ca31bcf75ad4ca491742505609054cd145896a59997,
  0x9a36b0c9ca2c5d1e5152d83a7e125554e083a7a071b4243ea8a5b47d479054de37274d82cb27a091b94c140e68db6cd51d89ad414366ca60a14662d135aa0b07,
  0x69165e9374a50749d321fccd48c751f052364f851c760e16d53d1e9328e2e0968f50c6b09e338fe9f106a39391d5152d1271f47341a8c1cd1b4b5655864e8b86,
  0x7aaa366e09130896f71464f8cd3e996538d733d364ccf744d1b4ca36524b53558442c2c258cd244859399f1b4a44d94e42c84c6c9b29d6226cd74ca3424c9f6,
  0x4f8fe4b60e48a0c49ce62832741d1b4caf489a36aa8cf41d1b4189ec9c9eaf4de8513622c398baa319a8da7c1be4e67a6c8da64fa13e7346ece2124dc74cd42d,
  0x3dd3e4250a518cabd20eb3aae93a262928d5652729e9fc4d0253d6f0be14f6f3face504b6d1ca39854ba789adbd3f271224d89b3049146b3c67cfe3658499244,
  0xa320d8258d1460cd453dae514f758a143c9ee
       ]) (by decide +kernel))
      )
      (br 137
       (chk 9 4 2 2 5 16 (p512 [
  0x9087a0a5250529a1c1423435d059b35418970de50e1e7316735c6d3649d292829490a28a94d84852cc14fa11a1168723483a18fa2ad374a5794b9794dc3e3ab5,
  0xf8b3167432874145c6064e8dcdc1ae4f5f137a1a7265cfcfe2655b4a4bd4d42441d56712359052bf2349e86a524650d5156ef28d87aac43d2710e630d68b8292,
  0x8d9a88b1ee35a6c48e7a948fe8e9f54a970bb93a6e1672cc59a960a5ec9c63cdc14a35d9cb39390b9b9be9e26b411fa3344c9364394a6b93d9c27916d724f439,
  0x8789bc8c19d4393a1e2c636174fb0510f60a6a88a7291c754a8d0bb26e0a4dcbc85f63a6f3f20b0f918a3166cd9489ba464ddfb058e833532949828506b50d36,
  0xca70e69b9389aa53672524a49fa5299a29f6364a63a53d29316fd47431c8ba793731e7f0526e31d375867e51543afcd6462c49920a91a4e5ed0c26c8bbcabe7d,
  0x7a7a7e1295fcfe19cbf2741d06a517a1ac20cfe37b34a1af41fd9a5e9f53214c56d9a79085a1a6a834d83facc33937a1839c143d3ea0d4b0f29e264a7b270b2e,
  0x48990c1329368328a9bcf64e94a141e4be3793259c995e95f1bc66d24bd42c6c12327a08b19480dce6915e9092164dc9ca0c6d29429f44d9ae8391b1864dc9d0,
  0x9fc744d86b50d3258c9d0905193327474e6bd27e8
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 15 (p512 [
  0xac8d21cb18e92d4dd055a92d5e94b4b6730f0fe5389bd8c8f31e5b1111196ccc8e8b320c733793f2345933267273354335c416b26b8acde48f2cd4993cb616a5,
  0x831dc8ed6ccba28771f4a9a0d02731336256da793e9f8d30aa6996c3fa1eb7290be538d345ca2a0a96d2d0661a3cd6286659072d1062056a20e0a7f103a1a9c6,
  0xf70b335d9a829fd064cd4608753c750507d87a127bca482ccc418b5474fa539672d6582c4698e8ee8d25c878d34252748e3a49c9699b455a891cb4c782a043b8,
  0xcfa5387d3348747ad4bc8cd25e52a598e2ee4e50e1e22cbb31d459fc1456e8abd20a5e82da234ba191f3722291a52668ca5e84cb366e4a60b558ea3420b332a6,
  0xa42a64bd4f863862389ac8b24685a0d4620c9194b939469fc1482af5ae4b43e87d1c53e4b94e35c3f9ae7d4cc14bd4881cd292968329c2ea3d6b2d848a325252,
  0x1851a0ccd39a045469627d2725c45a8e5a669f6120969728c42d4645d2e8329c2ed4e8f43ad4afa9ea5a6e25c99244b52f60a8508b2797a1167d23d2e23c8328,
  0x2a649c8859f46d1bc378be3ba7cb325a5da5c598faa382a4424f0523aa2b342654582a451ebd1164b8654199620c658d69723c96a468b3e88b20cf225a669cc4,
  0x10632c145d8da9712912e1087d25c8f94a3a4f8
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_0 : ClosedState 218 (rootR_0, rootB_0) :=
  (br 89
   (br 75
    (br 138
     (chk 8 4 3 2 4 15 (p512 [
  0x74b55a0d23ab3434a563fa8a8b90f50466a0b1d5ec1c668ab5cc4ca2ab51f1f30e32440d8e44c9b94c1d5a57c8990622c914c5722e54524c3ed4d0b40c1d7b19,
  0x78ab56c9326e1e0f231ae4990863f89b127035cc3c4d90298922c9192ad0fb2d83af492942a28cd43d03304a11418295b87c4c87b2d7222c66972cb559255051,
  0x639170f13d2c64e526532d5155a82c1c638c743d962a52522c4094145ae4711730921e829f59a15691b1cc92ff0f0c943d8eaf92d26c8b4a51ea2c1d5b1327e4,
  0x1290874f64ead48410922cd112948b124b3f87844a3a588fac74a65a5c9092529b21c66996
     ]) (by decide +kernel))
     (br 131
      (chk 9 3 2 2 5 17 (p512 [
  0x6c76122f4cd116a0a6e8993d9498792927958b90e25cc954590c144f5258294234a2281c7487a3e4960a84c8c424c3c159a609254257b2d22296a0a56c65369d,
  0x2206268e9861fd4230ccd4486f1953d515728c9f42e586668b19732730e4a11e4fa3eb98cc860a1965e9162f6325090f27e4725125555296697b2d172619256,
  0x7b0513b92a4e07196a46204fb2545d9a27acd1b5232e519898409f50f61847d7c7f43c1bc714f5255c8c11fd422e4cd44cfc30e4a508cd1bd13264c3939ef2b1,
  0xde3f8810ca37ae6824f92120616204d18e9f45ca2623e18caeb9a08c590d2d1f5138e91385a3c318da11e632e4b61b453266169105c9bc7d4668214d1992a6d,
  0x485379251bc48a4a42b0c8f9730b1229f3e851204299214ac799bc94c323a619a28f44890a5a8fb44288ba5894d16103370b637a160de8b42d120cd1d42d0ab9,
  0xe8cd2b51f259696f24b2d287231193a90a9192d94ab68b09035ac4a924449d21a29d4c3922549b45893e85688549221e5723894e4a12254996d13f8689865caa,
  0xecb44097221e3fac43e926ad21e40af45897a56a7c5e95a52e1e4dd0f2b6328f9288f31c91b345ca6e409234664a3aaf49da564d9462155a918e88eab4bd15a5,
  0x9ba8b1d15d0b408c89ef4142ccd1ee9b9438cc7492d151ebd0911527d928ea13f43ecacd32d0b4743f92287b1d290d131cca94a3d5a24b3710b474cd90a2f455,
  0x48b0e648f7344fe851d4a39ee8fd143361e919272453f43d8e51466a2725948d1334669d411c89232f792a8a8ea151ead2266692524a4da171923a4fc8d72042,
  0x5c88749e963e9370f324
      ]) (by decide +kernel))
      m0_sub_0
     )
    )
    (br 81
     (br 138
      (chk 7 3 1 1 4 12 (p512 [
  0x4a7c7f216c9182539e5130508141881217056798e20a649142ecd58a52c4acc754e3660c9ccf0b962c7dfa2448da12488914860ab914b11cc983a057b191aea1,
  0x35c0b2f45063e94b1457e3e3f98e40a24a094e45a564fc91c7c4f8988f8de8b504a73060e1725ec1c819418dc7cb891f9a97a3fc9d8a5048
      ]) (by decide +kernel))
      m0_sub_1
     )
     (br 138
      m0_sub_2
      m0_sub_3
     )
    )
   )
   (br 77
    (br 79
     (br 144
      (chk 8 4 2 2 4 20 (p512 [
  0x732c68af50714a44ab665a0f370d72854a44c6c5e8ea52ae60a204b915a2d50547902335730716a344e640972a50835ea262224f191024796b0f16a56a862b25,
  0x2cd72d60e41437a1e47b2cd72d63e0b94a60f0f48d5a41e6232c6b9032ed964f66aa50b98291abd01e7fad4578cbb0ab633151ee3dd379fa624de1e4fd33838d,
  0xe509966bcc44f4ad689122d4bb9697265a0e1b424e7728a82144fad141c2851acb20e68ae4425823e94a46caf49dae83972bd82c64918668d4539270f1fe5cb,
  0x9494cca6a530a52aaac1182295ae234af65a842f4cdaa996b8942b982c7c5e99a2b61217a66ab4b98782f706668d60a1856a16b1d15e295965cc14ad50c1c4b6,
  0x10505b54350533b383ebfe7f832660a9ebdc2947382a6f270c0c15ff1b24648ca568873828609cd4214282cfd5ed70d621ea52e59a234790ffa4a666b
      ]) (by decide +kernel))
      m0_sub_4
     )
     (br 144
      m0_sub_5
      m0_sub_6
     )
    )
    (br 138
     (br 86
      m0_sub_7
      m0_sub_8
     )
     (br 146
      m0_sub_9
      m0_sub_10
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_1 : ClosedState 218 (rootR_1, rootB_1) :=
  (br 152
   (br 154
    (chk 9 4 3 2 5 18 (p512 [
  0x553d55911354549aa8daae823548b2a5430f4f84f626f749cab8723569e55d1b4482eb567a46d3b5388989c3c6aa22938f746d5511b8793a9f8fa4b4134d5ec5,
  0x1f4a66f0307344d4f0f10f40d1353c6c8fa2642e9a1767a2a4194253a87c9d423351d1ee849a2d30d23de168484eb5da74114d4f51d6ba3e29b372a606a11ee3,
  0x7b95d4f59355111475ae614d132c738f8c989cdc4e93d275aa5487f5d54346e270f226275ae8f91387a3741538d34fc9fa128590942d0e53bdc479928f8cb2b3,
  0xaac7909da0d531f8789d649a61562aca987c4cd10b320c798789d64c7d0e29e9fd555f089a12ab3693ac90a5275928e8aea9af7426ab3727b416b88993ac9256,
  0x55595952c3c4e94af766b4427c8f93a7e14b0b445a6d709fa977d46d1f6888da1ed1698a13450f14288b2caab366f1d0f249513aa88fa7f131cd25a0955294a5,
  0x3c6ac4d2187b3512224fd9288f88589cf44f44b44e1e95a4afd50b2c264c78791311ea2893d6636a74a88fc3c4f91f39aac59956a14e91b44ca0aaa1224c9d44,
  0x9e9e49cabc844ec2467ab71b0e248a5d12cd19a2526ac3c9fa6e4fd4b87aae26504aaa7eab9412449b9c5567da42cd13d26d57446aafd8f93d648c92273d0d52,
  0x52c87c9d1b508e29d19334d5d5461f3d044a76266d19e2bd2706eca4
    ]) (by decide +kernel))
    (br 142
     (chk 8 5 3 3 4 13 (p512 [
  0x25966baa4948d744eca92d0c4ca4a42a8435d0752da2d35290f4b456e2e89b5c68c1d7a44d390a59ca854b34c7b94e19b1f88c3c8b95f8fa4b3310f89c6d8b37,
  0x5dae68a367e8ab31c7bced3346eaa314c787894a76d7a59173f52114b2946e56d32a64ac4e4a952c5dae54e3e334b5952a51d60f2d1a2216862ac3452e55db42,
  0x344bd1963e942850a96697a8d8cd2f4d1284de41e23551a20b1beb2cd11feaa3c9293f542a52c6b593d948a529c52c6c4cca626534a583b145acacc
     ]) (by decide +kernel))
     (br 98
      (chk 9 3 2 2 5 18 (p512 [
  0x1e4b3711351dfb0f4e9410ced743c18c9f26e1e5062e81c7c3263f2b21e426fab5ca44ae2e8390935517a0a9647e1e52d0f94c9c52c85425276492987c4e7aa1,
  0x8f0f226529ef1f7e8d343c4795e636361af4b564db253569a41c891c437a8efd0a7648fd14e13a0e8bc9c8b9ef1ba08a9a591f3250757c9435d0945c8f236a74,
  0x7a287bb450711768a0f5f0875cd39acd3c5769a3443ca831f4e97a2f546ab14e6b867b3b24157117b9933f156345ae64d2e4a66cdc4ddee8996b10b929eed32,
  0x87869a27274445593957c3e965753941c43e72166f71eeafa5c4ca5cac8ba1e4e9aa3562645e8b270ab274d59c94143e4e49d39216bb1f64cf4ac9ee3de0e26d,
  0x7539e4529aa55a8f137ec3c8b9ee578849bebea79278f8ab41d2b445554a44ae2e5ad2ba0c9da60cb419aa163c29ab7d295571f27655c4cba88994a7934e8f29,
  0xdda66494384a27256b87f34427da664a12899597eb5c95abe4f4b2ea31e4fc7deea584ee3711294298cacd1369519a7ba664e53f8894aab14a2949d5791e1f52,
  0x1b1f67f5528a558ab085df68b675664e7ea3741928af564f7282876ab4c41d415551b8f89d1c68a5355d1529d28a8dd04aca275592b24899926991314f14a55b,
  0x89aa5fa6aa3e6f15b89a168dd64144d14e97a0ce549130b6fa44ed7270bd88cfcdeaca37250a395841c7aa322e216f728d176b8a7839e47b8ab426668d933a39,
  0x5ecfdae5395efd05e99c
      ]) (by decide +kernel))
      m1_sub_0
     )
    )
   )
   (br 68
    (br 142
     (chk 9 4 2 2 5 19 (p512 [
  0x3cdc7b95e46c8a4cd56223dd4b2263dc7daac450220c3290252cdc9d11e3166e4ec7c9ca2a56f022048f6596713508a5c0c4ae6f8119e938f741cc59bc464ab5,
  0x294a47d07525a241d4517a63996628c583c248ba0b390f78f98f119bc94329056b86f44513688ab92811ebd68952b36686bc150f33466b4482c953a4f5969708,
  0xbd27535156a58fcb4088ca484d12693d3448fa0e559387d23c851e5364dc550963d0de2e8732730fc0aa447a941691b87abd8a35c415ae8391e4155ec54ea846,
  0x61e3160a9d89aac828c51af053445398e3dd8b0f8990519acb09f24e43abe1e82b163e544d1045b46864dc3ca983a0c414a5a19430f2d733c4ea2eab9584c99a,
  0x268c3c9ccdd7a1bd170df0518a68c3d4a21cf73328bcdcd718b054e8222c5848a34860ad745caf95807b7d62c44914851b123053445458a6894f0f18a688a921,
  0xed114e52a45211555258a13ebd688cd275222454a9089b49d090a74457a4d93ad11a2c5879e47ba2e2bc4dbde1e82868c44851a275114aaa0a991e8d12666f22,
  0x8f46c328a527d163994
     ]) (by decide +kernel))
     (br 83
      (chk 9 4 2 2 5 23 (p512 [
  0xb8290f6581a68f7d9962acf33d143055286d12131c7f939373d5e92109e9ae7f2449a2ea94a91568daf52a212578632ea94d518e3f93654af4548f28d9f62715,
  0x4e1edae9c9f6909fc5e9ae65c0c419566993a858287bcb4909a3050fed54da944b533514f71ef1746d132426b65a4e8fb05082bd92aa4244a92e893c5d0f4391,
  0x6992ea7a3e33aa68792d114d8274ab1ec4ecd496274d123cba0ccd11cc412444ea54ab37c14a4996d53fa14839567d84e92a96beccb6a892a44909ae68b4c0ae,
  0x9fd36bd0bd1a5f66b88727b05284d76989914132e4ad52f4fe4146a97afb32c3edaa8197b254d9f413a50b55f66b893bec0df275e9254ec144eb54e2274d11b4,
  0xb1b68c144958e7b8793dc7335cd11aec713d255f6af09d8289512c929bdf6184d14447da1234a74c79698e4e45d0f0de2e8ca6907b82b5cfe0826712544e1234,
  0x6658da30c4c1b47da9291495214a855a4427c3548f1c4a348c7c38abe4e69bec89a1f070849c451504917dc953a1af354c9073554225a451b4991741572796aa,
  0x4b4acc3d09095398611cd22564fe8703fa3e2ea31ee84a2ecb28213d7dc9d33928732750e849ef07023f2593a75f
      ]) (by decide +kernel))
      m1_sub_1
     )
    )
    (br 80
     (br 62
      m1_sub_2
      m1_sub_3
     )
     (br 158
      m1_sub_4
      m1_sub_5
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_2 : ClosedState 218 (rootR_2, rootB_2) :=
  (br 86
   (br 90
    (chk 9 3 2 2 5 15 (p512 [
  0x89ee67c6e260bb4147d3727c4da2644c9b5086942b44a6aa63dd3689c1c8f95383a36af9392746c1e5091f54210489344d221d321972b57d2c2753788c8e3b25,
  0x9b371116693b0711768a0f1f20f2195cb49b93a508d12859e143292752d2adee34465bdeb22ac4793b07908c545561109a5a2b290f76299e9d18a5d91668aac6,
  0x67cdd29908a14ec1c508d21a52766a829083c91ed109749da250d2c19b1d9f93f219b93a13617d1e17cfad10cd41d17689ef1d20e7bc9d218f90b22f1b19aab1,
  0x4d8f748d1b4459a11646aaa798e864a46b6a4f354748ebdd218f8a115ea4b0a66c9ccf243152429b98a889a31d89cac87a52444889424fd0fb7ab74b44e6e19a,
  0x8a1544d18d94926e94a36d193955889214dca091668aac68c6c8f66890aacaa9354252950916c58a81f61ed10c546e235552487a2e678da54887115a2a18ec4c,
  0x36d644b8c508ed1a0a0690834b44cb88b34444cb6694290c541eecbaa8a4b35a232c65bdd431d26e1a5598f86994
    ]) (by decide +kernel))
    (br 150
     (chk 9 5 3 3 5 17 (p512 [
  0x1c9d3f8639764526ea51624ac9b9be1da2970d758a829e90ec99384da12874f45067a43a9b2711f10f3f45b5ca5a7a4fd1747d2e3fb2c849af2125698bdd5725,
  0x970926c1dc8b4e91ed7454cb648cb4dd0b2a6691a27f18e4e885b1c9d3f9893f4689fd4a8ac252e0b121e6e8d9fc3f95e6bb3c41e968d93e39b1c4da0ebb052b,
  0x3dd363de9e07f52556cd3dca193b444793a9ba22d795cd4458b335c8f46e3f1522e8393626d76548a5976914ac7bada959fd15849ae10945596c72751b5782be,
  0x8f8a1045b35a26b9271fc9732cf7a9aac3f8e66587f5089b162aab44cb4bcdc55c6e56a52828e8bac7448ccb5591ecd11cf7688123795596daab3616336361ee,
  0x6458d21a4bd474b11fe6e2452747652971ee4ba468d0fe3dd22a183839d6cab1569bc5cac8ab32d9a5e8cd25e2ed135c588ab20c976697b0b0cd3de3b0719b1b,
  0x12f0706688722c994b9433731e0e2b294b455141e3f1d165668a131e0f31266d71565093732c23d9a5ea4e8319
     ]) (by decide +kernel))
     (br 138
      (chk 7 3 2 1 5 11 (p512 [
  0xc2855e45869282bab32579fe523269929d5610e50d047162c3c50911285568988744d9224f0f46ccd19a89942aba08a7d051d44d9622cc96b9614751335e471f,
  0x504cb35cc713f89889b5c92a2693a848ba5e528dc8c45941324d719265a466bcfe262266bcfd171af2792aa
      ]) (by decide +kernel))
      m2_sub_0
     )
    )
   )
   (br 152
    (br 150
     (chk 8 4 2 2 5 16 (p512 [
  0x88ba4d8e3074b9560c31126489528849aed1125658faa5275fa2426691152a243f5110f325a58ca66883a8d4a4467ad10ca49556649aeb31ae51a4283a9d7b45,
  0x1cd1087335a26baad663dd2126f070c746eeaa59ae4e566651aefd50a948490b6ba3668907484328424a541cdd1f29c9b51b44344a5a5a36909aeb35ec946888,
  0x5d93754e3e95c7444bf5964dcfd17a7ea16ab48c9b851d4c5199b3755a46d16b91b21e8dc7cd70e643912ab41d3635d272f507061224b1ac97ad11fa7d5389bc,
  0x24b34bd2164466e50b5c17b391c59a6bacca488ea234b9ba1622e8f42c8bc6e5625d5346c85a1eaaaae3e23c834ac91a24
     ]) (by decide +kernel))
     (br 80
      (chk 9 4 2 1 5 19 (p512 [
  0xfa2644e530f0a7b0a5263c8c3b8d63692647cc335ca2fd1860ca13352528d8ee8f86b31d079b93391c74326da3dd37324fd46e822ad1b538a75064725629669d,
  0x6d6291f315faab15645d253f58aa19672922644d8a44dfa8fcdd1b91a94999ee3984c9b5a2538c75986399592a14928d339a9442a56d17e9f48598605a84b248,
  0x3545c948672ad2989a3f1d23e94a36fd879292b72121f3311d6594b44c833fb148f9ae314b1494b335ccefd22631d8a59c6e6e44d253171d226fd103be877344,
  0xa343dd3f49e2631d611761e43e073d14e64a1f4d9a8a5a272946c44e1e43e6644e373726e7b98e57a37238eb146b8f71a263c5cfd46c63a2e94c1e3a4a44ca87,
  0xc9e9fb611fa92b1c206ae974fd9e8fd92ca51b9186d23e426960b45d55626fd9b855c8c8f3248fa270f213294694144c6510e28e3e958851c49911232b1d2b89,
  0x59ae32d3689a166a06ba8c6b3de6aaa833c4d0ed132a3428f13878c93f64a5341acf7168a245d090d6c943d56639b4b0a1e5d29a1749345e1f299e87745d3d40,
  0x34dc52e4a95c0c84932489fc0cf1347e6a92863a6f5558903494bacb11332c49d1da5e166e338d355b5c53d2b65aa46b8d78493689817761338a216b44cb24c6,
  0x44d5
      ]) (by decide +kernel))
      m2_sub_1
     )
    )
    (br 146
     (br 78
      m2_sub_2
      m2_sub_3
     )
     (br 80
      m2_sub_4
      m2_sub_5
     )
    )
   )
  )

private theorem solve_leaf : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H1 := by
  intro c hc108 hc121 hc217 hgap hdisj
  by_contra hno
  rcases hdisj with ⟨hm0_r91, hm0_b122, hm0_b128, hm0_b124⟩ | ⟨hm1_b91, hm1_b93, hm1_r97, hm1_b122, hm1_b128, hm1_r124⟩ | ⟨hm2_r91, hm2_b122, hm2_b128, hm2_r124⟩
  · apply main_closed_0 c hno
    · intro x hx hbx
      rcases init_r_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr91
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr91; subst xr91; exact hm0_r91
    · intro x hx hbx
      rcases init_b_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb122 | xb128 | xb124
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb122; subst xb122; exact hm0_b122
      · dsimp only at xb128; subst xb128; exact hm0_b128
      · dsimp only at xb124; subst xb124; exact hm0_b124
  · apply main_closed_1 c hno
    · intro x hx hbx
      rcases init_r_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr97 | xr124
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr97; subst xr97; exact hm1_r97
      · dsimp only at xr124; subst xr124; exact hm1_r124
    · intro x hx hbx
      rcases init_b_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb93 | xb122 | xb128
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm1_b91
      · dsimp only at xb93; subst xb93; exact hm1_b93
      · dsimp only at xb122; subst xb122; exact hm1_b122
      · dsimp only at xb128; subst xb128; exact hm1_b128
  · apply main_closed_2 c hno
    · intro x hx hbx
      rcases init_r_2 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr91 | xr124
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr91; subst xr91; exact hm2_r91
      · dsimp only at xr124; subst xr124; exact hm2_r124
    · intro x hx hbx
      rcases init_b_2 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb122 | xb128
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb122; subst xb122; exact hm2_b122
      · dsimp only at xb128; subst xb128; exact hm2_b128

end OMA.W315_121_R2_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H1 := OMA.W315_121_R2_H1_R1_H1.solve_leaf
