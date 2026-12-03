import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1

/-!
# Proof of `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H1.R1.H2`

Credit: @Goodideax. Builds on reduction `R2` by @Egor-971 (@Genbox, @minimumnz)
and the 512-bit-lane SIMD `reject3` propagation framework from
`proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_121_R2_H1_R1_H2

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

private def rootR_0 : Nat := 0x6001008000000000000000000000000
private def rootB_0 : Nat := 0x2000000000000000000000001ffe002280000000000000000000000
private def rootR_1 : Nat := 0x6001000080000000000000000000000
private def rootB_1 : Nat := 0x2000000000000000000000001ffe000000000000000000000000000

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

private lemma init_r_0 : ∀ x : Fin 218, Bit rootR_0 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 99 ∨ x.val = 122 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_0 : ∀ x : Fin 218, Bit rootB_0 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val = 91 ∨ x.val = 93 ∨ x.val = 97 := by
  dsimp only [Bit]; decide +kernel
private lemma init_r_1 : ∀ x : Fin 218, Bit rootR_1 x.val → x.val = 108 ∨ x.val = 121 ∨ x.val = 91 ∨ x.val = 122 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_1 : ∀ x : Fin 218, Bit rootB_1 x.val → (108 < x.val ∧ x.val < 121) ∨ x.val = 217 := by
  dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem m0_sub_0 : ClosedState 218 (0x6001008002000400000000000000000, 0x2000000000000000000020001ffe002280000020000000000000000) :=
  (br 138
   (chk 8 3 2 2 4 15 (p512 [
  0x2204388eead2c69235c48ac54e12f95a2e69a8443df66bab43fd4258a1ea74aa2c2f850d0d3321e8ba6650abcad7d9a6959434ad162947f0bed32568b49d4f21,
  0xacb1428509f23487da8281154311a67a6b0cab13f981134a53ec9e9632d42497c6c4f4b14ae5a84c9c959631948a9c174a3508d75684ad1759dae7d96329134e,
  0x509152afb28e5289f09f6ba565f1b88b93e34ce2d73ec8a12d3ed2b22ca52b0905d1ed2b408e2294529765e252a0a852a294b13fc44c3d2e1a41a47e204719e9,
  0x28f293f682d74ac4b4be659227c8e23fca115295cb4ad0e31b5891749ca4bfca514281518710e2c50e28925a958e2a146e7a2c47f88652a844a62e9c8b1658a5,
  0xa0a622fabca78bf2d2529895b
   ]) (by decide +kernel))
   (br 68
    (chk 8 4 3 2 4 15 (p512 [
  0x12b67c94afb8bc8435d2e81828d21254e6fb528a513d0f2bd261f252b44a140c241edae1a46d4a8fe15a4a97c93294f23fc932548ba724bbec3f92a4728642a7,
  0xae6594a4e66e5d68c74968ff6b84baeaa37dc642946a0e26b174790be6d14a296aa9bcf5a21493e53793a3696cf5f70f10f4c5961fe38cc44de1f41142f97d8d,
  0x815449ebfdf67cc6c4f9fe15b414dc8a20440a7c5f3fc4c65a4c66a204a5bfe827c915ae262529f214ad1284e64ba373d7dc5c5066e658875053d4dc790bea31,
  0x2632f28d4b1352a5ae4c4
    ]) (by decide +kernel))
    (br 74
     (chk 8 4 2 1 5 14 (p512 [
  0x71f7174ba04659ae538d60d6d72792b35c20b3390bec909af171a68b0aaa77f8a73fc9ac84a534cbe21c5f2946a9623feb6bbc84d3878a328665b4c52c85027b,
  0xa47f9ae714b8aa338d125ca53ca9c5092745d294e433996548a19ca94971c5a2284388716993f310e297538d30e6a50e297459b43f5f68494e68843da22ed0ca,
  0x92d74e451b441ccd20d6fb2bd422842eb46423ca9435e124f9f63edfe1fefb8c8ff32e2e344791a23ca12fb87a5c90a6a7fa72698268c47952877344d74ba2c1,
  0x388
     ]) (by decide +kernel))
     (br 83
      (chk 9 5 3 3 5 18 (p512 [
  0x3a58d3cfb98e9c422067922c3c9b4486be17c9649be4761e54b40c6d214ab0f0651f86b1e54a24e7920415502154288f4f2332f8791033c9165f878790cce27b,
  0x74466561aeb64d6623ca94989311ae564f5f6977f84095af9154a14fc841e4be348fb3e497af869bc897a421274867a6b1e52fafa0aa55e4bcabe9729e5fca5a,
  0x7f1e4a09fa8ccbcb14285f504b1466063f503a592b32c9796256dff312ea7ebed2f1715a52903b1a4e0d182a2e84a944c62e5f0fb4f52f98a3b271961dbe4fe4,
  0x93c3ee92369fcff4bc649695334493cae0a2930546606205fa40c7fcf45690a792c6622d7057c83fc155f40c2e95aff4bc743fcf9388ba3f9262947c9fc93978,
  0x92f3fd659c82e95b2b819053f50a0baa84d6a51aa7da5b3d9890312f27ee7057c842c15033f43ccc6960bef958c6c49cfd4265e12240d360a296429e6625886b,
  0x7f29ea09a72f2f238c143895ab12629ecac40a629f16935cba56
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 17 (p512 [
  0x1658b8a5cf91fea37d83b17c9b8be7c9147caeafb326a48a59acae121ae7921cb13ec4bdae7da5c4f9fe87a15161334d4574b9f250d3752bec849f665cae42ad,
  0x5f3fd9a9125a7c90f4b662c51621f2fb949faa18b89d1514c4937cb140f5033348aa1848c52525083998b473fcbe3dcc46b8fb40926f925d167113e7f9fa7c87,
  0x4e49a3643d2e9583bc6d0f484f6344a8915210d1969aa4b2be87a041b53a5888a4846d3e543311023ba5c628ff688c5228d11161e7b7d849be4a3927311a29d0,
  0x27dae958a7a1e2ebecd727c7c94a6b93e95d6c3f90c7621e6bb3539354a322e909466bcdc2e8219760a6a877908734850535a94339028ba4e6b946f92fa8487a,
  0xf4dda27ec6c5898b190b16598a3e4814d47c952d13165a26ad18da330f21e939fe25d31415a3217d82f8ff12f0f7db45164c4450be3345d1edf6d1849dc174d6,
  0x13ec426a8ba511f635c7b174be3e596810ff4be9a9c9fa9b92f4745f858fd1744e6624bc9c989f32d879399091d3fc19c5d969057f9348d97dae1635f028952f,
  0x691e4348f25f52417434d6cbea4bec3c8d
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_1 : ClosedState 218 (0x6001008000000420000000000000000, 0x2000000000000000000020001ffe002282000000000000000000000) :=
  (br 100
   (chk 8 3 2 2 5 18 (p512 [
  0xf2b52b190f921d464984f3fc6d5489328c6d5791235c23cc649ac4a90be44a1c548da95508b1119509624392a5f14689568b11ac81c1c23907bd90c6d2254f17,
  0x2c81a8ab11f6872562aad0af7fa6e4d47dabca9a589109a109fa338e25091e568e6cf08f455ae569ec3d8b267cc4a497d6235cad4dcaf22a678daa4a6a8f4388,
  0x8b8d8f940c7f0ba9506d998fe95abe12a11625d454a627c9ec6d226363e4a91a41c46557922b11222a8d26b8aa9c284710fab10be3da1ca5a24958d8611427cd,
  0x58bec28df6207094cd622a533266b128d5e45c542bd463691e4a88f549131b040cf9379fea92be664cc5704b479fc957d8af1fd162bcb11fe57ccc7c9f43f92a
   ]) (by decide +kernel))
   (br 73
    (chk 7 4 2 2 4 13 (p512 [
  0x757c145c8a154a5468a5a1f4fe0593da0f4d212839244e9c48da160a15e48a9c5907b57973174247d14f032843da561e1970f4246bcc48d8af87a1250c5632b1,
  0x27c4fae45ca5a27ca98795ecd0d16689e2743d9a2cf21572232b957c841ed075387ca0ea92e53e2749167945464628fa5d334d
    ]) (by decide +kernel))
    (br 140
     (chk 8 4 3 2 5 15 (p512 [
  0xf21495a43154587d0738a99ea3142a71f65794f1712b678963ed468b7f8a32a49506b2854ea1a6e7d91ecf14e819279492743ee6519fe6bc5443e2a39a2d02b1,
  0x8495a6647a6eb9679530512135495b3cc25c8fd23c19c8f67ae542172af40889285529529682839cc45d0fa3f8c22a6fb5069690c54cf478fb1ec90c554e0e6c,
  0x2e99a121274dd4647ab4a0ae42bcc647a859e3fc0bb354b6b68913b87a4ecf4fa2b210de678a32bc5791ed5a585195ecf32c9ba2e988897fa2a9f90a1c2567da,
  0x4dcfb35ccf19e6b9f64f8be8abfc6783f6567d8fbafb55ff4b2
     ]) (by decide +kernel))
     (br 88
      (chk 8 4 2 2 5 15 (p512 [
  0x32a4c9927456529bc5dae23d2a0f44ecdc4e946fb15e73508848934d5d41a849a899ca69f490a364e9c4a982829ca996a4eaf1528f3f447c0c95096738791681,
  0x6dff0514ead8cf578e62bc7325853e2a67a9dfe266af29cb7d2c398b957d1c90bfcba2a41ed15a3a3e0612c2f90e67abca94a83995c4b45c3c5195e5c94e2bd4,
  0x2d19f3728622ca77d98329d439bbe68e1171549d1b45c909a25117c909ae4acb5fea1236909960af18c6d2132cf6484cf236909967b1c8471cccb08b42c7457c,
  0x51a8e46cff4254e57b5c658c2568ad4594e2bca77f9fc2e8678fe54d1d1e17ccf458f69508faf8ae35c672f881b3c5f3e857398d133c8b29c2e893c54cf7d9fb,
  0x454728ba3c14f21456be948afadbfc5694e5188fa39fe5d04f21c7b
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 15 (p512 [
  0xe842a7eb62a4cf214d229c3181c3e4213e67cdc67857a7ca12a642354431ed46fb11e27ccf2be430f438b91a4839124cd9e4f84322acf7d823e8321879852aad,
  0x67f9131b6a91727cd320e7c9a503286ea2128198471286379fecf0ba51a2a7fa7c388afc1d152e9fe5ad353fd9efb0e6429aa6786a9cc8528e06184fea10de2,
  0x2725d5868a174d2fb1022848f83c153eb913e7d85f1f6459054a6425048b87b3c679f68da7d4221e4148933bec8b1ec8f0e63691e9f5c9a2484a154a543e62a2,
  0x2d8451be8a3ec6b1f657a0a0ba911a47b358ec51539051ac6945839dbc83ade3390aa18e72114f1526b1d479032424f521a08369173d484d229e070f24e54a82,
  0x87d10aa13460a33466a0a5d11221a0aa30de1bd029d20aa91aea126650a42829c55e20a1bbe46d20a3eaa54e9f1f641cfb0b6a311587a1c959aa7f22d42cf1f6,
  0xea1112a328a53e3684a2e32d1b45e1eaf146829059b850a8caf8ba0e8487ca0f058783f942af90a9c7f8d12859a4387220e8aa3ca309e85908998d68f28cfb40,
  0x12145c838d
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_2 : ClosedState 218 (0x6001008000000600000000000000000, 0x2000000000000000000000001ffe002282000020000000000000000) :=
  (br 138
   (chk 8 4 3 2 4 16 (p512 [
  0xc8e31920eb097289c2c8ca1e0dbf562256c6ac458bf4d35380345b2e8e2a1648293136492f859fa8ca1e5347f94a21cff537dac417c61589c434e52a0c855a95,
  0xfd855250f1f687bf4c553c4c3488bcbe1ea286929d4513ea0ab5a64cc16eeac4d04a52b58d8cc8408690974a352926a0894a84fd5c92d0e2578ba5b514751422,
  0x2b588325628152458cf469be68a514839f6451fa69a047dbe546a71f69692e4be1e4247f4642e946af292b9528af648a16290f193452832f3e47c9fd5a4ac973,
  0x8cae4a58b1658b1388b6b254127f0a5c8d719687ac4b68e248a8c51c1e9232e5e25ea193e51b5cb11f67f7cab443d8a568d72952f52c97ae4ad35829f1940a93,
  0xa321ccd122772843eccf27c611af6d5098a659c41fdf6838879f47165ac44089f34e8a3eca53492f16287d2481
   ]) (by decide +kernel))
   (br 86
    (chk 8 5 3 3 6 16 (p512 [
  0x71d545399f24bc6f3fd2143c8592b2486b2d4bc4c476163262e4d63242d1944c3ed2e3dc5dfa226c91449f3ed198d8a7505172f319878fb263191fe52c3e4285,
  0xc452aea49b68361faa51ae5f3090b0be529842f8f671484e617ca52428ba5c858de529ce0e952668b8a58394e4844b96e323f473192974ac3c7e9094860ec090,
  0x5a302379a72f8492b4bd4528b073e64225e58cc5fa731ae4fc95c2e5e2947120e52c853e063a29852d3794b14f2f27dfa1f6a1c5d2f25b193f4909631d7fa5c1,
  0x484555143fe4235ccb197213d94a1ec517e9072fd2c4f89fa292f17c2c68a508ea95d2e
    ]) (by decide +kernel))
    (chk 9 4 2 2 5 19 (p512 [
  0xca847990833e562da84e219a39a84cb1ecd15c992125451543899e29cbb4b0aa43cc92e8e23aa8a1c6322565d1c545858fb0af4b33dfa730b2388c22ea5d6295,
  0xbc35a4c97d0e3228afb43e2e2e444d2b3bcfd731a240bf50b14e2e4a782993450f63897353c65626ba5c969fa3559a15ce642c368aaa1334c23c8a5059a19138,
  0x8a1ad131e4359a54512146e0a7da1eb10d2c527d4e6b816d0290ae53114a259922272f3ff26486deb18ca14498a287882a1ecb3487729d9e17c82a1e714f89f5,
  0x294679c47eb2c17d4a7b5c88121e28632a2974509243da0e4de8a7134562731a2508d64987721f13143070d669528a132d0f2367ec4c99a1f0707742e0b45589,
  0x73468a7e9c4c2b10a21b467a32a299c679c4d627ca527ecb1dd134388724cf64d44f99f2f19e69162fb19ea166ae4314be0ef4944cba3d850bed0f389960d6cf,
  0x699e134cf7d8cb514d782a1e286326138abc499f64bd426589d32464cbd452e8c91075099664cbce232ca17e885a8a8c9f450a9c4d142284a734696fd14e490a,
  0x7266b2c7d8a565c4c2fa84fa35c5f44ccb226cd3b91346d2120efb11d0f16f9790708f1b486964d490c5d077d879879854e27c51a2643b24c51925199e49b343,
  0xf9246368ec150714b1320f0f1c44c51905d359b41abc9191ee8a6108999a5d28cbe0a52e89216cf6d713e52a
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_3 : ClosedState 218 (0x6001008000000400000000000000000, 0x2000000000000000000000001ffe002282000220000000000000000) :=
  (br 61
   (br 74
    (chk 7 2 1 1 6 14 (p512 [
  0xcb4527211fa5345d24c7d58a0411c651921d8ce491279db5c1c8925f0d71948196a5ca958a9c7da42a3109124e67114a6a8a75885f29c9721c4b9cce217cdead,
  0x43c219caa4688931267f164972e89325dfa24ac44e5a22c4fa2c4d14b89
    ]) (by decide +kernel))
    (br 83
     (chk 9 5 3 3 5 18 (p512 [
  0x95489d1ac96bec49c1c408d6388ff045192fac490889186bea515e2fa3c8da5ac93c95b2c4a91729a9526b26aa4a0618757952378f69e8f162549f452c1e0b0f,
  0x62670fb7fa5c24d173ed021d9a285588b91a252a365c95a850d69d2329786119d62af908a9ac49784b588c6610612054a3ea5c5ca745c9b51e0fa429fa68ac4b,
  0x7f9f32f4f47d9f2b18d835d4697a77278487d2328dac4a98193d4be0e1122699c588b138cb457a4ca98a83895e408c31b3cb2414aaf172659ae5e2043e98499a,
  0x24d0a185aa1aac51953a144670f24e8814297c2053940cce28cec935c87d355522e4318eeb118ad54d4e3052561f7512be4e0a97fd3e5a28e662bc5f06f4c4a3,
  0xe85184f21744717c40b55355183eac552fb22e4995a3c87f9ac8f1628ba8a54bed7206240ac5ae184a93ea5c51cff25c6a097409346d04261174795294d67867,
  0x24d445429e45693a549034cd099a9091c56233d15a0c84408e21ac11557974c240a9642117a998445461329fc1dcaa855881fc6ab124e8da0e8b87f96d2c5899,
  0x17435b3c6a8e24e90262952a31fe12f9d8667fa8c7f0ba3289a854087d54ac4a993a3f69652c6f2960645cc
     ]) (by decide +kernel))
     (chk 9 5 3 3 5 19 (p512 [
  0x319e37c1ccb0734b90e51b547d899a2ecb579462c46183a9499a12528b97d94b2a65b2b9085c9627922458bec289627d1bc1349097c649d464a9f0fa49851ead,
  0xc4d1f6cf3543b8b97dac41b88a511966b8b2279847d3226b9625c8911f4d7279c52e184971972f2c4fe06b0a44f4b946fb0a37dc2425dae659f50e11c772a4a,
  0x914a6f0e250c9d8ca8afb0d1479fe95a0e0d1879f68f41d4b1720a438d6a94bae414a79355225488ba94c90c22127fa45a70715e37bec615923e87d679c5461,
  0xac4cf0772c98b074991920a37a8a818a5258b13aa741754a678ea7314a6d126af478590da8f0c481548cb14a678a533da28f4392134c83a430f02cd0d1e43e0f,
  0x61acd53781968eb10812c59a6b8b882ac4facb325528f11e3e8fb1f479408874888bb2d3d28d0520b070498ccadaac50b17d8de2c48ba4e8aa725f32d224ec95,
  0x6a5ccb308d1424d7498fd1c4fa082a32619990f42df643cfb21e2ea52163f88b9a671499094eb5d5e2c47d88aa4e40bec99a9b0f588fb3460a0c24b0c268b34d,
  0x936b83540cd114afb65945268a3344be5d19649bf4498936b99671146875892e0fd41562cb25cc9549f44e8a525c39d1dae51e124cd0f40c2ca948125da21cc2,
  0xc49121c97129204328b22e90ea515df66a86f4b92625c1c52eb133c87689dc4845d20440b5d4a4999e32cd554a2421c30b5d4a668d13345292624d9668d3428c,
  0x12668a
     ]) (by decide +kernel))
    )
   )
   (br 62
    (chk 9 3 2 2 6 18 (p512 [
  0xdc1c8934ca37f8a34084b50543c6ad11967e9467c8926b984124cb26a268152882a334d1657da32fd5887e8d6cb28c689ae2a9a69f14ab139843cd72f25592a9,
  0x4afb0de52abf2d0b1506fa7fc6416c9f28c7312e519adaa505338eb4c1cd0f4b8af0f23115e61528171fcfb1f63fa5a6b4f852bed0e43d62cb90ab4569fabe87,
  0x1f6b121d4a3786f38a8c43b2c6a90e1c546972d89132c512c41ada651a3258a1e28235b4cb14650f18d244b8d75246f29546f912e524f93fd47133987f8de44d,
  0x90ea766b4ac97a49f6ff519294b43c8c289974b121c6a94a7c88a21c4515d2e3fd3e6b658d33e4285626a9f2294de17d0ea30c22946135992970c28f258a4a3c,
  0x135d26508cf519cce2b123a2c82e8ec18ae26b978310b2229f6b15441493e0a45091c83a7efa529bc5ac761583b9596b2c4a57d8911f2a4dac61294d65d1a611,
  0xb83fd9ea735c5f296320e69116435d1e637da8cba28c578fe3994251a942bc93659461271943d4f1533dfa0b630a4c2c879185465d14f538be5792acb22a23c5,
  0x6c42c204ab1d46e0a5282aa05f68ca8c8e9337d927244af87b2c7d9468cc569a254a72be91164538911a92a68c3c3c92222a912bd4e14f152563250a4c2f85f9,
  0x294529923b53c6c528cd525af0b49833ccea12948388110ecb28d4a5b069a84be65837a94cd15c9f2199e731ae934aabc6688dc144794a7fbec509f6cd465461,
  0xa7ca4a822dc1c159aaa72168d9426b94ea30f2438a71954a66b2cc61c4d72840e3051e58a50b4c3cb2ce623ca71ae7921d920e2d7262228b290838b5cb72b0c9,
  0x4544f1a632c5d319fc309e47ca8c810ce4f89f21c2b29c437d8a527c878d81597c8f8588f21ca11c42f99e529aea310e1f886cb2d838
    ]) (by decide +kernel))
    (br 73
     (br 139
      (chk 7 3 2 1 5 14 (p512 [
  0xa28428942a532512074539252f190a55c8571856232c712bc5c9bc85a8709478792c40974f3fc42aa6b64b9ac2c5522950b1b538a92bca72c42e59653c552b0f,
  0x904716d624f84b1ad7254cdc388de2952a124fd0d41d8b635ac5421bd3726e050865291d4e1bd12c932c589125ca5c06553972478935114e5ca842e542954854,
  0x12a8994eb127ca
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 21 (p512 [
  0x3d343b90228c5d278a34795ea717252bf45251e2d95e60423e262a11e0e4b9c45094ea4a42226a1a633b42d1b978a123e330f0fe5794e124fd1fc7752a5612b1,
  0xdca70fe3b8a716e2a1cc7f1dca78390d2a4550706725abc8ab5ccb0d71cc19c7a42c1c9782b441e5966895e5392e613888c92e23c4b9dc93751422e51e24f3b8,
  0x13414973f65a3443c8ee3391da686b0a24b9950b0522ac90ca8aa624bc6435a369085d1245c92e8540ccb0f2854e0ecd144c409a23ca9c338fea1308a10bad11,
  0x3448929d2a6102eb14e22952a1ae30c24b952d1e1749115c2b92d4e089278ba4c45124476324a525a9cb98dabc99a3a7ea268396553c0f63a8dd341951e85829,
  0xd68942a50c52d8ce378a568a7c257276794a8a8714ba9c8797595c1d7251c24478cd1ac6d5088f06b48a9ca5344ca1d46b13cb2284cb48452b451329d1235ca1,
  0x92561e0da429aca30a11bd464faa49eae4958a89f21e1d91b1ad3e52942b9908d10d691254428f252d9eb91221e54ac589a9c379a2388d540d15488f211e9d09,
  0x5e3206748a943594a4492e2450a1ac8547ae482aa63a27ccf838b910a5c8b954883a44692e67a6b1a626b3b32e5a4ecff5ad4b12ccb103498e8a58dc14659727,
  0x72422cc1465a0e9f33c398ee3595233a843b996911a225c6b454894f9c4deb925234dfa969fe64a0a53ca312252c15f240ca34143c94ab912aa9172891125ca,
  0x1552aa102551f274a46f85a3a0e6421968f2560a4b842c1469a24a14fb4419d219f90b484f28d93b25285225a642d
      ]) (by decide +kernel))
     )
     (br 139
      (chk 9 4 2 2 6 21 (p512 [
  0xc5fe2bc9f40a245455a4cdae314ad7d87e90a611bc813151e3f52aa58c90b4ad5b3247fcc495a0e8f20e47becb79f7131624fb442153123cd6244697da9d2ea3,
  0xc9838af2fa7cc6e2afb15a6aa254e2c47c9aa4486315c9557a842f9f6ad0be57b14319f620ea1316168f1923edf244a9e26324ff484954d429a38abca76493e4,
  0x21d077dac44486b2b4891491e224a54aaa66e3e47c8b12f8866b22a5ee0f2b1f298a0e41e561bca92065a10c7cc6d4b4ae6ea10486be2af3d2eaf7274ddf23fc,
  0x54289047cb529425927dc1c218ad284478d60e88a4a97c43262896493f151ae3785f7da96560716ba624ad42c911252a16fb0635690e0c643b2481508a521749,
  0x66295a17d871a616a50a92bd12528be957d8589ac588e298ab41bd4a2b93e262ad908672bc4342cc58abec1f6c95fcad3892aa1838a1344952b4578ad6495232,
  0xa12ca51ad1314aad2d92d1ac950fb3cab4968f2a539a5c46c2c471228c26b29733648ad97c2b95e7f8e2b102fb5d628f314a92b4569425d53d4f9aa54a2417cd,
  0xe93e2bd5a27cf21c5621bd131c4ad07eb120e37a3287a628aaa4968e2549b46a94a851225285f2f30f3ed5a1858a79262839529d35a9c17d5a1bd3e1e4b92a54,
  0xb93690b578a912db595ea51b49f8a839a947dabcc52422059a4aaa449e064a99316caf17e8e5ac6131ac42a69e6f878a8a4258a9495a829a8df318ca3c2958a4,
  0x570fb52a6319079529630f05e29ea52c6328706f18c6b2e49bcbc8a95e31cf45695e95879f61525b0be57a6f0f2631990a7c4c64e7e8952a4b95049fa49354c4,
  0x4342c52ac4
      ]) (by decide +kernel))
      (br 81
       (chk 9 5 3 3 5 19 (p512 [
  0x395aa94bc4c216cf508fb528539fe7d84268b193ee82d52624c49f9699e710e241d1b454ff698d51fe311c632295f7215684bcc5211cd07224a55494d035a295,
  0xed5a17d2f6886f24e67912d51621bd9e4492b5262b2d14fa5a726a8ce7c8f925a37371fe7ca6efb538a11fe379aa44a9cb1344a5548388fb58922ad344544b15,
  0x53a5a4b612b19b8a7284870a74cd3796a5c1cd02891f6a554c647d8be7ca0e8e8fb23d6f12f84a5a83ac4cf579aa122a56285097c938a4c565b0927e515fe47b,
  0xbec7d9af090be6f578d54c4911c49a9ff211122fa6a989aa67abcc5538cf29c53c558505b979fe671fe29d2b7daa64561290cb56221242533479033f54ead067,
  0x8d76c46bac4508e235d6257cb612214679626299c524a11226f64aa47ca928da6206b40a375f2a562679095ae572d53c5448692425ae7d87dcb4e235c4ce4e7f,
  0xba08d32bc0d497409057fac54f1d1a6578adb4cb1338ad34cadabc8f1624fe145298a4f99df6379330de23ca5225f64d285525252b13e408e20e2a12b562fb96,
  0xb4af083bed652e8e6b1355421feb119cd50ff959f6af1aa695382fa95a2524890e6ad284a754c849a89a1845d204fd588908de68cac85cdd5b9986f2c4d11a23,
  0x2d5884289a8f5487ebec6117d095687fbed091fe99a12ad1f6a9345131b1f69592f6a8af2c4d51628492f81be46a876898da9c41cff7d86f1a70946e5a185aa4,
  0xad0d297cb42851e5785893ea28d2fb143413465a1a24d5488f11e7da8441ca0cb542b10a147847bed414265aad15aa994c2c6291e285f252881a3c508a53e5f7
       ]) (by decide +kernel))
       (br 101
        (chk 9 4 3 2 5 16 (p512 [
  0x5496344c6fb4784323d2f1221d9ae47a5e3f15c4b5022297c17e1e3395e478793898d4e3eca72bc12d4e2bbfc53859345f2813f852bec2f868bed1952a3d0eb1,
  0x3f1535a9c2b8950865c8e249c962bbece6318471378592c6b035215215281a90aa517d4187b443c941195153987935842a94858d7831f265504548d639a8230c,
  0x528f319272a685d4fc747c86152c4c35485979211949527c85349aea925e25f314652d879070f242a94288e22293e5f14af9908a94863a35626ad24248899cb5,
  0xfb4bd5e4ba1c4a86f3ed5a4851e4390543c43d2a6f57b54e7330551855e4e915295031f252abc9124289ab4ba00e379dd03224610c281a7cf212f98a0f27091,
  0xf688a2fb1bd4a1a28f2248514a6acd4189bc23cde61061478ee81548979bc870de2fb544bcc2549f63ee429f5687925f2d1a21f8de30a3c408ba828a2a8a42af,
  0x790ed15291935d0714a19d7254cfc54cdc5c8a968cbc828fb505155c8fe5798c549aa629ad3e25caf14a6a9844ba4443d21245ab41569bc7d92e37a2a43d0510,
  0x3f2111d4e8da42a1c0d61e0da7321e7da166b2a3054793e1ad0aa952b4446497409225798a56c6b21caf2164b8b9478d681090aa4c33115e91172484a690aa94,
  0x2d8d70f5292114ab9204a94fa5c16d5e18c5b242ad2bd3e27daa27cc287121289aa4f8952bccd30a3c56c79878678392e224395486b44c87c14938ee4fca44b9,
  0x10f10d0b24e29430a04388e44eeb78b908369ac7f4aa7a9f0f987a7e095
        ]) (by decide +kernel))
        (chk 9 5 2 2 4 21 (p512 [
  0xb1fe6b27c3496c9d9cc1fcba3990351daa14e84e356d4b54a3eca73fd3f2910f33d097d8fb4ce8656d039bcd43b8c299c742d9aa35a8e1adfe3790725d055b21,
  0x586d25da225d2d1e54e29ca514e6aa840692ed154a5427476a18e64b883a2a730cea725d4a25487424849cc7d8e6b918ca7578b2a9c11d9cb451ea514e9f5491,
  0x1c6132f568a51f652a5caf5c834a3da23ec5cc152f549cc1741fe8661509aa09f378fe61569721f66a94335682584e2ad2e411ea5309aa5ca84e625c712e4a13,
  0x579f63ec2ea72a55c8fb0fb3451ea53549f2d82e9859920ed523a8783b6654a4eae4d627c4fa9c4bae5530514a50893a0afb4bc97a0b2b848de4740534128491,
  0x756c24b93441855f3d2d8ad3249d354354975693a294c95386c2897223acf3254f4f0be5c94a89359e435a7a294a11f6af172a94793311f4b6ba1c35e3614ad7,
  0x262a0dd276790341d0945656a70712a4b91af27858cf8e8a933ca58aa5c15a6aa564b3254e479fe7f35cbc29d3d7d82e8ce818c2a71ae30abc763ecd74bc960d,
  0x674b48db54538a725d4ab92b61af095066e35e0e2bc2e4ad849a28f2d8a92e44ad72d1424145725687eaee93c6d4b6a90f2b5923
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_4 : ClosedState 218 (0x1800000006001008000000000000000000000000, 0x2000000000000000000400001ffe002280000400000000000000000) :=
  (br 160
   (chk 7 2 1 1 4 13 (p512 [
  0xd4e9a6448cd12187abf657c95944c92c3ed25ae9a1b490a336560aac5b53a6692aa99fa7da52b4890d74fd12160912ab33d4e34d73471fa2452e7c94d57582c9,
  0x10f41c534ba316b2b584fdae52b92161b69a354951f47f90a32c10f
   ]) (by decide +kernel))
   (br 148
    (chk 6 3 2 1 4 10 (p512 [
  0x18149ca6ccc52b452f1277d96f27e66b924e4bc9f68a66ab0a8a752d93a5e67c4ccf8f9b799e5b50383c9440e86939a627e0e27d0719ab94f452aad423360b21
    ]) (by decide +kernel))
    (br 100
     (chk 8 3 2 2 4 13 (p512 [
  0xf4fe36830ca548932a52a217273f54d7d90b466664b4a7134fd29eab92a8c95a26465ae4650f44d4e34d0b518898e269d3c1a67e92ea5208eb0f1f67e9fd568b,
  0x787ea96ba31636a85311c61e49c89bf50f237317d90b46429e628cc3e6612a449f2a120a4b9f2a71ae53cc64aab096a4ea73ee262bb053f5138c8d729c9699b5,
  0x2624092a6d3f433a373319a7ec944794e43c874be5ad30631cc5565a81538d71433325e87a262326f4be36a749b0444d03a
     ]) (by decide +kernel))
     (chk 9 5 3 3 5 19 (p512 [
  0xaab2be53cc530533a396d4ceca97ae233d4f3044bd5f5295f2759744d8242d9e2544aaaccfa3d760a33665a948b51c2945f539162a6a13f505978a551d3e9b19,
  0xb4f10342dab5fa38d70fd89a42a72429891b44df2d112b2b282b055b4c4f98dd3e5e29cfb0a8a2cd1419056b8d77d898d3cd72554f1b1f6539a640e3685c9e9,
  0x7f1029f8587caa31b54c93ab285c3cac846d8b59a79fc1f70b316b29f82925484508971a72140daa3150b8287eb55059e8a5305132b24acb6a70f24aa9a3689a,
  0xc3daa21e939215ca02d33f59e2a432e0b0f4bc3e47f2a60a34cd79792d2752fd0ad71b0e23fa544153ab6a7b214fa9c52e1eaf92746cac8cd65c3c49913acabe,
  0x6a2d427dc4d8a314369f669a2cfe127052374d9392f44dfa30493a5697a8496bec258d352926414a5af8d397c6d2524e54c849390544c93d4d8a4151349d5297,
  0x5c6c97a0b2129e678a1a990b97c4d46c10a192a0243d01a6a425dca913b0b4bc85b3c95a4e7d95d2553a49d599e9255959a9f82ae490a36495721a649c6d0703,
  0x6d4a185ab4d09521d0519685c9e1e97843ea6a3a06d349d059080c62eb154237ada85a2c938d83e9676285f8587d42d26a132c938fe97898fb2063160a979a68,
  0x3e494fb2a692b547da3651aa69f96c1489921689ab2f25a4b9219992633469926a1928d32376910f4051b4acb40e5970552d1c93a3623705999a22172712d69c,
  0x4851328ccd4b492a363461e35ca344df20cd50a972546d27147136a80a48128d0e66d653f0b2363e6662864a3149d2554a1427d2cacd275
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_5 : ClosedState 218 (0x800400006001008000000000000000000000000, 0x2000000000000001000000001ffe002280000400000000000000000) :=
  (br 85
   (chk 9 4 3 2 5 20 (p512 [
  0xab1811cfd60a0cd7a0865a9443e6649dac419967ccd5a218a2a9fa6f2bebb98aa0b527c8d5215427f0c182a9a7ea7c6092e7c93f0f5388ca954d29b413e64b27,
  0x3cb298a6592c6b90650a8e2e2beb19bc6294268c3e6645d4d354a6c3c851a280ccc28d06899af1ba7837ccc989070f0d148a566bc6e4aa92568ca423e5295753,
  0x1de0285a163644cd325e82a82459de4252469c867a7f0d146517978a722cd1ab856d4e45d756b45e5a9989d196ad4f889a7b3534e424c61e970ce6294a2969a4,
  0xd74d541460a04a9d2487a66b7e8487a03358ca9c344e64294912c95cbe96575052a6b4cd41cd4e7ca624b15bae92f57da2459de5a256a4959bfad229da74f04b,
  0x451bf487a6b19418d39ea7c9592f879053e420a830f10260cb4a5c6c13abf31628574ef2f25f13182b17e840662ad8ee46ebe95cbc7ca373d21e97c4d219a889,
  0xcab72d9ad3c20cf94f52137d7c1a223262996027cb5e2e2b6d744c89d96ba52cd16584065a8c9a74b5769e4ad0f92cbc378c57c92128d1210ead2259646d0f21,
  0x5d25498c54e922cb292988a12149d50c8b628c144cb18ca0cd308ba932d4cd69a59594cd0f293895b6ba0deaec3d0a43da643d2d25aaba677d8c9194c55d34c7,
  0x1ac4
   ]) (by decide +kernel))
   (br 84
    (chk 7 3 2 2 5 14 (p512 [
  0x727d01698d14947d1cc9710a9f29cd58293b42cb3a77a14d63222542a310a829aa1064b9aa9f2962e415a21cd2d34c56a7cd599c847c8f987a3228cd729d2eb1,
  0x146c87b4c42c359f280a3da64b84ba244ce369f41a1ca78d5214cb13a429aa834f8851cc68b2d4a27c249ab2d13e65a752f0514e25d4a809a3130ad4f9aa5390,
  0x4b4a
    ]) (by decide +kernel))
    (br 88
     (chk 8 4 2 2 5 13 (p512 [
  0x12b482a1ea796813a8c42a7e831067f2168db5d4241d972721e6b996508a535c8f32d261e435d06c11ae398ca8ba563fa5d025346220c608fa5694b0f49e9319,
  0x590b4bc7f0fd1ca161f473a08ca931317ea0d42266659dccf96d0c2952e4cd4943ce6525414f997051aa3e90630453a5c46d073e93a60a0d26274c142e1e1fad,
  0x22cc3a7eae93196a851b1270f32c8595da0902262a55093150435aa1a0ab25ca04d14bbf498a166
     ]) (by decide +kernel))
     (br 86
      (chk 8 3 1 1 4 15 (p512 [
  0x527caec3da643ca11fcd322e2df0f53a7ccf13f419a90f33c3061ea74053393c844f89f39a4e27ccf116631fd2e8788f13e358e7172b68cc944649e4b9f50687,
  0x9cfd4944590a47922d351a9442da68d885a02d3466eab3a7c464d35295d34ccfab9631972556d5d8796f22ea11a6458a18ba4501968a134c9f8dcbc5285ad4ea,
  0x7934c4cd8234a8c35a7e8794e2f8fe42d0769887a9e3f616218fea10c6978999622f2d4
      ]) (by decide +kernel))
      (chk 9 7 4 4 5 18 (p512 [
  0xe86d45906a14f8fd34d5b2e269d948920a9f8d92920369665195748590b95b3caca529392742d4287929496329f998854eccb10b3510722d3346d4a80b4e42b9,
  0xa6a7938a1304a1bf48f14e47c9ca08a74964e7ea149aa52a090b93a745254a4e9d469a167e91387cfd9e505291056293d4152fa4c3c4164e87c644ee0a87a167,
  0xa76cf21d1b50a17272667e8fd2da1653a5c52676858814b4fd20b27d08819ac6546c106f8ca02465295087e9a69eb055d3450b1964591292a17198795d495191,
  0xda68295b4cd358c9191a64bb2d1bafa054e22c6b9f47729c68a4429d9e21ccf30a8473079504a16294f050d3439024fa0a8312b8385ae8290cad3b46e0a13595,
  0xe0d69dcb4cb4ac4ee971b22e69c865e20a909216a9bd2f45ccf87a4c398c23e64e506322569d9168da84d343e7a4b4fd4ad1b978d31269da1e699972790a7c41,
  0x5a27190d7699214665689a84fa53d1b0fe8799e25ecaa7a2c87b2c41da75f12f33d16399972b12e6f232a79fa242a108daa4eca5a7629ea14c65a909fa6b22d9,
  0x5a42484ee43d6f574851ce9e5f5214c41fd167732da241d0b44c9122642a0e48a2e2e14b4f4f948542d734c62b2e661966b865c1cd745b4c688fd96a1e972969,
  0x10f52d2d0ba0f542698cb6361e285faa53e4509a6534857c8a183a7c0fd35cbd4a4fcc44b9fa6
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_6 : ClosedState 218 (0x800000006001008000000000000000000000000, 0x2000000000000001000400001ffe002280000400000000000000000) :=
  (br 85
   (br 63
    (chk 9 7 4 4 5 18 (p512 [
  0x89be4e464649f327242a1c0ca3a431b18293af94f44c489cc8520a58c9c8bb789117c3cb252119244c79a7be51264c829f2bec9c9287215a4f334de2e9cd3e83,
  0x575f52c40ac4a4aee50519af94321538d10d22e873c9aeea728695a164164231e6b8dbed3f272268b9f2848a5be6062c4aca9a54be4c151e3646cfb49446df29,
  0x89bed8a1a258b2c1633185a569ea36fb2369e9bebe10e314df0911b438c56897c1ad5f416c695a36fb1f6770d160a62cba78bbc4d03495190e681ae7052374f2,
  0x1d8b122eafcf4d628f7f242968c5a5cf44b19aa5a374f898431f262b344894a2e9cc977d9412c453e2622cee9ed54aba3653bee565f15a688de509930d66f7d8,
  0xccb9e8ee314cb236351ddf24242162639a62a715a428ba7752913073244def90f22ea948da1df61f29d0d6871cca5408fb1747921d92891219898a52d1bad903,
  0x565cf42872d22f2b49492d14e64592d04bcb447171fa0e75f27d7f84c96c6566ae57c89b0462d492a543b7a5c4fcc454a964229a2395a3ba8f4f27e36fb22644,
  0x1352a744c65e975394f459dc368a52746d3058a57c6d0c11b53ac513a13a4b9ac4d25835a569d22c9789a949110a629cd4e1b4d108552982a1314ee1f3554852,
  0xff130d11bd9645d135a54e7310a3784894245a94f929e909fa2ea14488da7353848be5962aacb11335a9d2e4b226658ad4b8a9274a1c4da23f4306968194f175,
  0x1c452e2e8da9c8ba8e42596b291b4b69ea9a5e2b6
    ]) (by decide +kernel))
    (br 65
     (chk 8 4 2 2 5 14 (p512 [
  0x91ccad9a8694286b29d5b10a548ded54486b8e7352369aa52c514e18b7d5ad0f99c9cae89d92aa5f2334954a4629fa94d64692b26688bd672ead94f352c6629f,
  0xc158a2797143438c8b5a962b4aedad77a093d52e9af9142285830525aa1a67530e2b19389126a8ba426587396be4275f240a25530f16237902162815660a21c6,
  0x191a28ca4f1baf9bc609425048ba4c8b29d8a21c7344dfa46d2d18a2f9fa81b044d5f23e5028919a4aaa27e96331cb8b1204710ee44c732789d2f9d68610ad50,
  0x17512c518262a6319099be55393884a06c5206a5946a98b927356360d649c9d1b898a5e05054a5138c8cd28ca99fb25354608c581a67171037c9ab21096cb9fb,
  0x870d2266d13ec35a66a122df23e4d551e62
     ]) (by decide +kernel))
     (br 79
      (chk 8 3 2 2 4 13 (p512 [
  0x9c2c2f56cb2a7aad85f1b9abec1bd2742885464b10c59ea4f3540882962852b4e61cd1610a62a0487a3634e433510242c9df2354f922d1249c8525ef92c662a7,
  0x28ad32d2e359121aa589aed64f46aa552146c35a16231aa7ca42cb1522448b3e6fb053786d4b49d0d138b0497254894080fec695c9d210e643a4e82e5c6ae4ea,
  0x6a42c3545ca37c9633115a9891214c7ccbd0518a58dac3f5ae811a860c14b148443b444152e98c964e1ae8934c71112688df5513a42b14b58c5408df339eb2c4,
  0xb11272572184a16952422a4c58ba664b6162b4a193be445d277ca2497aa62564e2167a25e0a6d2b2426
      ]) (by decide +kernel))
      (br 135
       (chk 9 4 2 2 5 16 (p512 [
  0xee2f52a4c8b2158a12afd4843045589a42828e24aa8490cc45291642b14561dc529f2730964aa14316b6c5a9e4f17da654c2a8daa498a4c68248593a99064ea7,
  0x95174847e98acb28e4bc4e821dda61bc970b13347120bec424d713489272cb411413bd1cbead0ad354692094125c8ba5aaaa638b0aa389b5497e89d163318c80,
  0x7721df632ef9378fd2a59750ca5b068e1f3093048b499471fb09504d14bc4c4b92a218a5176861f66f294435355393852bec52a545b69e8522c72254b11aaa9c,
  0x92e8939840bed311528931492a828cd8cde4c46a99a58cb52516319a786a962858fc5ad4ba6a83779381bce6a525c4b8de891f27148b2caca5e294c19e8c9a88,
  0xa6bcb8c54b4d14d64f3d1a23454a4b91242a5421aeaa4c846291234d19348178567734c228a69328260e8e97d8c962a45954a1acda9521484a4c97a7a7d8933b,
  0x8121c8b294890a99693158aea4cd9a36a84c5125ada36998a16695b4cc2158
       ]) (by decide +kernel))
       (br 144
        (chk 7 4 3 2 4 12 (p512 [
  0xc464ab41146a18cb35e321ae95c9517549014148c9a72d2b4539ae808929435b224c1968aeea55cbf9bcbfaa6cb2ee6bcac4b63269a9ebe14b094052d336932f,
  0x16b294d54643eccb35c8138a3224af9355533505f6ad1c49ca77c8f922662add4
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 16 (p512 [
  0x2859e8ef2f25f5f8d8506aa50b04f92aaaba362b1dd530629b4ad398c51352fb065a3154b8dd3e26404536369e862a0a4aa566ac254b0c57cc4d1ba79be4ea7,
  0x286f4ad4d25f4b163690691ce5e2fa067729e4265e81d4e3212f37bf47c8da6a8989432f6992b4d4b17ec244265e6a8d74b913199294b51c6f1827c91658d4d2,
  0x9e91b4f69e6f7d865a5c8528668a2e4f1bc1acbe498a95dd2f5284e9412f9272746df34f89a2484a0614ab1a9657cd5509bcfb7e8930a54993a275026f17c8b6,
  0x6892d4ae4a1af09345250a668b2c7e152628d34f21626254e2e8dcbc6a52e4e4251b9eb5c5498a4be622132f8c8a992b2cde1bc45e7ad72f9272ce848a0c9d17,
  0xc818d768a2e464df4f14b658dcbc2147625a56a99933e50b1bc85cacee4640b4ac7744c9abec989474ccb13997e9e8b25a23696915ae35cb7c651b848a346c77,
  0x167b09658ad3450940c84909659aea51fa8bb065633443b14b7d0c1dd7760bf6262b423952a7a9428d5a68a5c3e4c58b9098c93d54e4acb146b1c4e5a35d0945,
  0xc8951225298258d1ba3c4d31021c9d0e33473488714abecbf4f119929a2594a18b87324b6332294a32974c485d5e1224abfc2cb78332a7518c95758e5254e4a3,
  0x2c92996425454b5034ce2f3d1ae58e5aa5a0613a96b14a9898ad304a54ac1adf3139389392a51c250398895c24cb928934146b9a2a98d905284d74c46ad2d138,
  0x11724f2514a5d24a939cc98d949a9318ba5a928a5424814aa32d70d74b87725d472b0d74cd9a35d0358e4a8cb
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 84
    (br 159
     (chk 8 3 2 2 6 17 (p512 [
  0x2292b1c5d3590c3c2862e42d019692142d511926ac5cd19ac4c33493cb5290b190d948e4b50f46e9e3ec43c2c85c3cabc6ca7cad3e26a59ea2a1254b94a64b05,
  0x493109f2c6dafb0d66aa862f2109f0a135a8c64a4e2e35cfd9a9a6284c985c6c334cb21c838b8a8c5e6a56d3354c9f928c8ccc42e62a4d665a29eb1a4a98b2d6,
  0x2c7f1fb9f19a1bc7fa5a56294b168c9cb690b3266680a8a4a4fd42c9f0b135a16a31a265a5c4f926a13265a1952d3266b172524c65a32493254a5a960f251279,
  0x3
     ]) (by decide +kernel))
     (br 88
      (chk 7 3 2 2 4 12 (p512 [
  0xaf91ae1d483254d71a25292a7327e5a0c53a9712e4193a8c92a3ed0b96851a5da22547d3f54e43d97311a232c53a04c99688323ca5324fa28d2619a8325d3b07,
  0x90a3cc924c649610e2cd53545a8a364e8259927d27446d1741e465
      ]) (by decide +kernel))
      (br 144
       (chk 7 4 3 2 4 14 (p512 [
  0xb4b88324c829aa7cc9e0e9f20a8c8d323cca3f84793ed324c6593e49c3c929ab19197054e93b08993d2e69ab29ad8497a0a4c48924cd77c89734d3f253565aa5,
  0x95b349d19a1f283b35968121c1071740c4ec614192693c3c6592d274cb41c143e95aa115182a2f337c87d127419ae4f34d2b13a69a1ef
       ]) (by decide +kernel))
       (chk 9 3 2 1 5 18 (p512 [
  0xd1f4354da3ea9d921266725d1b232929f449d1ba68d192cb465a754a344b918485a3287a5acb07d529f2a3081344fa5ca5c66a844b5252761e29e368ca0d3f05,
  0x612167d479f6d314f47b254a4eca73ec6681e43be433506979a634d1951cd428cfb69a953f1b129a886d4894232c3693a93838659432d27423a4c874b8651f66,
  0x3eb4c3eb254a12e871961f5a6a50e6c9408d721c34d4a6a9069aa8d3f1922612a89a9c53ccd2622f2f518a724c92856cd525b289314f2d4969ef9649654cc344,
  0xe9e66b265b0f0a70a5a88a54eca501939fa2843aa1ea889751926a508b8e66b4ae0e52b265b1312e1446d25d0e43d0b043ab46d1f4e623a5d921972d2742464a,
  0x31734e6a24c1f54a53926d314a9d25e66a7c54e0ec5881294c943d464a354ad294d106ac2d17524fd98a5422ed5989029aa92cd1f28b8975293f2f25e4393b21,
  0x5a3c284d665a7e2f332967ca763247d3f41a4c969a544c52daf8a14f992cd0d3529134b85c9c2759aa589f294b1aa297d754d8b8f9106539a29d12f354cd3266,
  0x874784c5a7593554a21695c1d9351928a532453d9252c1e032d196398a121d3e1a64b8ad32daa64a3c5199a9f09f1c94223c9f6692b07929630938592d57cd66,
  0x8594ac9a88c927e8b2522e5284abed3a64bf41a69f32cd57d89728ca1106871427d8a3b1a7c42d2bb7ac628d4b4ae9ec925e25d4649992a58b834e168bcc4838,
  0x9493e0fe85a966b64c5c42da68b8a54e8931076695ad525ed320e
       ]) (by decide +kernel))
      )
     )
    )
    (br 79
     (br 141
      (chk 7 3 2 1 5 13 (p512 [
  0x53e4ad28c499f2b1315068521e2857258a0a85b341bdf65ad573ed0620a58a0d4e28e16414b13f852912b90afd3d25829a64aa9c4194e50ac44164aa7c652727,
  0x35c5b4948f2c69da4c6b1aea30a341535ad8b949a2e5fc3753a0c5395a1e4fb4cc6f42c23a6685e4d1620a69a9d262c5035187f6bcd
      ]) (by decide +kernel))
      (br 140
       (chk 8 5 3 3 4 16 (p512 [
  0x9e9acb065df6fe9d52c14878abac6612bacf2c70f2a667cb4628a125d4ab997898a0c2754a56b044eae6424ec8f2e4835184ab04c504ed756360973034860b35,
  0x3cc1315aa32ca31aec1314b11426098ad5528b9196519a6a51facf94a0420d3a3c941368b92841832795a4d9e2c4b932d2e49d3b35c8f2ba99a428b11ea31094,
  0xd70d59792ad350895a2e65bf53349d031a6a394a943132f28cd51454a1163f8e693a84c125c60a0d6228d8a097a693aa55c84b9fab114ab994a4c7e8fa20e9a3,
  0xcb041659214bc0ff5d9790e51d35a61ae51a42ad2e4b14b8b129c
       ]) (by decide +kernel))
       (br 65
        (chk 8 5 3 3 6 14 (p512 [
  0x569c3c3c87ca747d829622b58340481b4c828fbac942699fc509f645cd6423543f9fab113ab99286a9636f4ce2e182f93547c9ab211fa31926b1182adc161ea7,
  0xd542b90e249c69205626289d3344a99b35315730513b67902499415b45895a5b2429ebeca0adacb9384f55196a4a98ac5fa3547e8e21c60aa8ae66a20ab96289,
  0x28612fdb590740d1712e50bf5021ae66a846949ac495a0e8b89398a6b18b3345d077d86aab4d1315a6a324e409072056245e6a2547e8631d4c52e8e3290cf40c,
  0x2542e8df2133420e5d1be4266b54266fb1128b9271fd43419099af909fd0cfd7d94235c31c9c
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 19 (p512 [
  0xe484951273194f19c409048f3c8decb1554c4b123cd33146f658e693109b7ae6828cb34e5a97893b2c7324e433b13b2f86998a4123ce61c4f9314d342a2e1ea7,
  0xed4240c3140465a0683a0a50b0649a032713a569723ed05406bf352769390369942459fe420f3273f437ab43f516b914a81b4e4a2de8b2563985f1cd167da862,
  0x90514ba864789d20b094d52727216a8a8214d1632d0749c9424ce245c861e16c6b334fd11e1e4cd369f63edfa8b50ae4479262c4b934cf24acde31283cacd33,
  0xcbd5ac527e998b128e4e254b11693ca82a328a8b928a52c62e2c4a516252a2e9d9093f4cc4ea9a32c6f28e132726a66c840f28f25cfb2e86f25c714ec960a197,
  0xe8b83890a4e8595aa516260869a946fb7a6a2b4b14ad2e03f5694cd7304e615a44a94b142a2df6a124e1a72710f175086f2251751869c9d1721ccd1aa7c90f69,
  0x9c73518a345bec11c6e4bd1639c3d5a6f08b8ba0a2da76959a69090b4a4859fa84a2d5a1c45b5890b117335d55f21695a667e845975a6ad47853036b113b858f,
  0xa836a54318d61adf6839e4970c635844a95a60e4d3459743ed96479a649cfb1168f3688fa4cd61ead1fa498f2398fe4c546389120d4a349c45d0b4cdae1b88f4,
  0x85a0281b4c9092a2961634c96c952729495c2c39c1d174b86954c699476b295271ccf2fb2e92524e949af09213212a29489528e164862efb21693a023ee2f2d9,
  0xbec98905295176ba8cb14a8d544b046087928e16426424a4242a369d85f67c883a1694a2e534d595a5c25df6838f27349e5a35d4322c95a5e479ae1647d23d41,
  0xcb35c858fea52168f1c46a8fa33ed632d4a40bec42d07295970f25c24f2d1e51724e83c3c3cc143986765
        ]) (by decide +kernel))
       )
      )
     )
     (br 83
      (br 63
       (chk 7 4 2 2 4 11 (p512 [
  0x89ae5bd5fb298d628311b485aad312117441244c525890c94494d67da3765224c62326292ce6a50d34654fae889d2dfa8da4228531106fd588651e4c92c5028b,
  0x9523d4758bec6f25c8283124471214489a44
       ]) (by decide +kernel))
       (br 65
        (chk 7 5 2 2 4 11 (p512 [
  0x53f4c62b46311698c6485232fd67ac4245825c8824792545d032628d903191032758c3c1b4854c5aa6b85d204f91a4fa3e48ca4f0f588fd5c90f28460a158a93,
  0x7d2b48908b1ac3588e399126f60972811028c9fa464d
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 18 (p512 [
  0x5c82a128bc65966310f27a5ccbc65a36f93c91e1bc37a4f0f3ba4c7d92f416328da1e8b2a61be4e95a521bca1415538c9cc232c9c3cf21fa8b5088b7dc4d4ac5,
  0x319e48545a946f5688b0a197887d4d1622cfb34a94da1a72140469cbd3ab9087b4d225083050735a32d31a6a11bd020fc7d1e41bd2f488fa47b2c2048f35887c,
  0x428a135a1e935890f65c9c3c91225ed3067699367a2028ca52410aca8d25fa2c4a50a56983ec4f69a94b149e9a5d050a32a4a965e58a52fd4290922c7925e908,
  0xe42b198c641bd26518a6a6acf53ca6a9f4b0cf49cecd60d53e5266f8d9f65353b34e1e23c79112908953ca955a284970816aa5a3e92c6b8f91a5311fbec39a36,
  0xa9321e479ae791260d507ccfb3a2d1e24dae971fa25c7319f5f2092d25e66a15881bd2a96946c914b4849da1e8d9fb2f57d4aad2eaa599657c85194974aae257,
  0xedfc6aa8c3997758ece7715db3b3e5e35c731ae811bccba98c9194649267d0d549a84d7a0830435d265e4aa4225e87d9cd745996a556831946afd9cd721e479f,
  0x36a5a83cbc97c0e4a12e36d310f25473214f28991b43d2d0968b97bf54aad03f8baae8d92d12f0950452ca4cf10992a373120ac4998fa4d5215095d3f47d2843,
  0x4f43e5a4e845997132131b11238a0450a631736865c5d1baf91b236d755487a2f4d1f26aa972d1fb31a4cd44792a1130f12e3ca5e8b12f25f0740c81c3e42354,
  0x529f249a021a30940e5e87c841ae5e87c6c678de8790f8d8689043c9aa6d34822e2e87a373d14a64adf2d978c9a08a54b662fd10f33dfaae9
        ]) (by decide +kernel))
       )
      )
      (br 92
       (chk 9 4 2 2 5 15 (p512 [
  0xd1512854a58bf42c5535299f2724a8ccce9e49d0b2b23f4ba49cfdb2a5cb48f211f0b485a654cb13f53d5093d53e0aa52128292624c8e14b0bb2927a7b3e7f29,
  0xc595dfd4a42cd324c102d385bf441da69ac84858a534c93b288bb18e73326641d099d94b85c9d9e41c2854a58a0b09162a8bf4a69fa67d5c295a72197935314c,
  0xa6b2c8491265a9e8f44e5e29412a8f528a545c2c4e9034124285a5689cbd9f350ba49e9a408a14160e34ca12169998b691430724e84d348594234916184d1c18,
  0x99611e634b99f27126a38ad67c65634114649cd23ec8192a82a3c44cfe161a70b1a4fbb288f41692212aea374d28647ab480a763257c4fd5b20d4e423150b212,
  0xe5690a1970953d17a4d3632b112a58499c064aa4824d632151424e4280a8a9d12b4d938a508b24d9e52a76324067a4f54962c1485a3245d130e66333d070a37d,
  0xd44ad69895938a9c25011a67aa4862cbc50a168b8de3486d4ba3c685fa93cae334d14a40ab2ae94d5955d7da1e32d279092f33493cf5495161225e9733cfd19,
  0xa120e4ec84c53f5494f5012da9585
       ]) (by decide +kernel))
       (br 81
        (chk 9 4 2 2 5 19 (p512 [
  0xe8711548f509d4d12327e9828120a4643e9d55a69678711cc4ee128b8ac974faad086c11a699c6d0e5648716f938c18c9fa21c751fa3a9ad9e6aab4d1314de83,
  0xb2167da5e4788da4e1d9dd263ec489d49d1cc8b27e7d9f446d19829dc465a637cbc4487d1d51e459f643ab54ac51fa2791e4645f3f48c8be7ed7d62464fd0c23,
  0x771f2d7529316a85511c1d97150a3cd71ae1ad331430b3f51e63588324a5208c92966619244a0e611f4c68f19a8b9aa18cfd529bd5a3f50b10b478a5a7ab50ef,
  0x5731c88e42e0ead93b49c93976561dc5d8985f39b2452845b269e17ca139cb47e88f0ad1364c64de25c85dd477142c58faa4a3cbaaded711f3343ab49e85f254,
  0x7a488505697af833e168ba3cd799c654a11e4ab248915d4852eb12264c60e4491ea503e85a0e23d2f170c9294b184852b4cc930ccc20ed34654a589f4d20633f,
  0xa12597c1d1b252989076981aada972247396c2c42e2e45a12425a64248b96cd492a1242cd56994f4965b2708be0d2b9aa5235da6404d34c4b196bf4679095751,
  0x223ec9d192e88f11466a2c44a9f171ae2fa9e61212309cc2e86123d096499e224faa112e398c97e8d72554f4964e10184916c99acb429e4ac253322d923eb4ce,
  0xc23e8c910a974c49350c64498de24c7c88b45e5ea7a94b16b9551dc49992a18389719e3246a99319baa0e41ceaa189b04508851cc8f22d92334911f4489cc3c9,
  0x12d1f47742cfd0fa4985f4bcba4790e23ce623c5f7e8a7c1d0316e4ea120a84a36d70
        ]) (by decide +kernel))
        (br 88
         (chk 9 5 3 3 5 16 (p512 [
  0xfb0b227193f54aa14a90b0ff07294c11fa47a0f0f6585093b6b8baa19967f06089e47d7c878299223d432714260bf4609426591f1924e839f23347d50c3d0693,
  0xac528fb3b22e0e30a409049392f074ce560fe85a3c334a547a26a125c44c1f616475092e77688a4b24a14cc909058c85d85a9443b0438a5dae1f4859161f4968,
  0x858a17eb34fe295314cc52b2c988a521e9ea1131648a55099633d067314a23ccb99882305068512b4793b879331cd42978ca2c1f54a296664baeaaf893a16479,
  0x70947a666793b879ce1632411c954b99f4155c4b9832b32c4b8972194f4bcd667e2c5061e89a3635a2e837e921106fd2367ec2c898a19089d28541848cba1907,
  0x492a2f19b284894724612219fd0f1222e9a2cf21ce6972167cb2c20cc907e67e0d571c818d1e87984cd2121ca269da8466b449da2655d4144d2e5159a4709122,
  0xa0dd427121c11c819383fa4e9d19c98c6eca6310967942fd19244cc92859e6b903190c9938cf18dfa8c9270c638a84d71af192e8c90ba81992a19fc64c9c94bf,
  0x41cf9213270313255a50921a1a4ecf0b
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 20 (p512 [
  0x991343cfacf0899fafb14c7d6799d1f62eb561e87242899f2334fd34c631fa3190a6f6485d0dac933c7d8fb679926f19e730627d43a3c18d1e44c9537a2d06ad,
  0x2262e928bacd3fb251610f398b63f1826f0c28c92e7e9a655cc68b6587f4bca50d5a094122e8db259a32d0a3e4e6295228b33c8f4386692a8992c4f1f612cd23,
  0x5651c90f4c4c14fe830b072978c1a0bf4898c1848d596a372b2169892a89c64de07e9886f9f83091d1f0b2584fd0fa0aaf133190b294859bc4ac3e665252f14f,
  0x8d625ed32e8d3233333f50fb2a5c478be0a134d1e87c2c454890b2167ecbc5f959f2730ee8c8d73e4394ad073c92f3e50b89a1489a7623ce618469cbcf952833,
  0xbe127dca4e6754b86b21294c4d211a624294a84d734c5f359445088244cfb959a755129898a79b513484ba6992b19072879214bda634c69b54fb42e567910f3c,
  0xd9fe421ab213e96533c4854a6498c1e64a8792a4bc9552863949ccea35d0709618284c2ce6950cf92cbc838cf359f7210cf90a5e174893ec7d359251f497a944,
  0x2e45cd596284cb0d542cd64bcee931969789c642799645881a0e971966ba4da627505356321ae3ba369322cff2105d3983b1ac950cf1050714cba31c965e4d47,
  0x68b2cd7939168d8a1344a79968b0d1a4a5e2625e898e6a18bcd411649c2c691972f8b8fb8d8c92e23fa548793cc411b97a4c975094f25a8dcbd056b885a5f4d2,
  0x170c545e1281cac8bccc24e9f1b196354f949c9c6986f45ccf22e4fa58d73447eb2cd34b8fd35ccb34d16525534acc9216978ff17398cb2be65a9ea6a4e4f2d0,
  0x284cb197
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_7 : ClosedState 218 (0x6001008002000008000000000000000, 0x2000000000000000800000001ffe002280000400000000000000000) :=
  (br 83
   (chk 9 6 4 3 6 18 (p512 [
  0x8d2399b44e8da90c5c3994afd4287d98aa51f6f9568912aaad0ad4892e85588a7adf553149aa42a12929e8ca9fb2dad9f28acbca08609cc4f25e5a90c5e3b13,
  0x9ed5282f98b8949aa829f29d1278ca0a183634b94244a944e9aa912368aaaa3ca0a8b1aa629cc1f248d8c8b4e9ab419788294a62974a594b18b513e4d22aa745,
  0xb1bec82a3a52cae4f2120a11248d1d356a85092e41516527c8f94f4b322b47a789d3ecc518a82d05fe2529d1821cc8b304d233a94459194e8a1448b318b27286,
  0x10a4ea0c1f2bcdf69e959ff1d82c9c414968aaa63e62e4c5fe5dcff9e8be94b537d8730e64b6587362c7d84e94a6b284fba8bfe565050505f296be282414f549,
  0x279a58349aa344bb2f1e59612e41bfd4f324968c54b4f33d9595f58d1b09f96a2e8d9e5f61f64893ead2527e92e8510aa1588849f295a742564b4e9424f90a6d,
  0x2c6c27a97a954da7ab71d7fc144ad490f93ca53170e648cbd5a3288cca439bf50ab12824b482544c52ccba6494d304a8a52f93c8a09930946d039e8a09ac60a6,
  0xb696294c58b91d2849792265a7b037f8a5a073d3ec45c3da5bfcbe0d6ad9f6ff4b9e42841a48b2469e4b8d8e64264a5fc25a063989ea96f37d8e840d4a608fb4,
  0xfe4b4a0942969933d1dc0f4d22a901425228a8fd42884a2b5b24b2b4b92c5093d488aa4751934bfc1dc6d528510c5224093e508c11550a73979aca0aba9691b4,
  0xa527a9f22cb31fa948fd968a51b5927d8a5454c9475
   ]) (by decide +kernel))
   (br 69
    (chk 6 3 2 2 4 10 (p512 [
  0xbd4aa12262641bfc9e8f9899132ccee53c2ea1c2f88e909fafb109a7a5e485f236c4e2e7fb346496653c4f9427ebec58a0c7da42a58b9437f9411dc50bfe2715,
  0x2ae28adf1304
    ]) (by decide +kernel))
    (br 125
     (chk 9 5 3 3 6 17 (p512 [
  0x51fa4393a855091322658c548556c6c938b1c9d2b7f902378b33447fa5c68a859a3fc7311d7f13b174292b252a1c9c57eb29ac5d5a1663ba4ed1284a9ab54b21,
  0x3837cb5194e5057fcac1bd35149fe688c534493cf462a1c851a289902895295f22ed13fd2220a43b153e1aa388d6312249f1127ca62a920a4fa7a7fce4529631,
  0x4eac73d3350593a2612f1320cb1a266f969274543ab14d1192ada2896c4e72ff26a9695745439cb4af588af15e5f9e853caf6695f9e94fc990c7329496953059,
  0xcb4fd25d9a4b4af27d0e44c54bf42e99250914a3b4459a056225298dcd4318a399a2fd18a59cb44e99a7e8cd96a867a1facd14259cf44295ab18ac5c9495a2a2,
  0x8c51454340b44a795e524af948a4a6aa3c4d1528ea6a2b259e862c4d252860aa5127a2a922c6b9ca535145a9a6aa0cb69e20c73578b3262cda74a11352b4a148,
  0x421483599132c55a451bc82a6a44cb320cde9d0e2359f2a49669722a58e0a5895a9f1927ca6a5488987ca226b2957479228899ac8337a84589faa4a5244d0b9a,
  0x4d2b
     ]) (by decide +kernel))
     (chk 9 5 2 2 6 17 (p512 [
  0x4668e70934448845529274f5132da79ac21ca5599122258a5094f0c5529424f51239962474b1a7cb5a25f1222ccc129e7fd04599832da58a1344c139a0e2f13,
  0x3c9a8de5bcbbc9e0a29f4954d1596927a0cbe4a5148915bb1d05690911bc8e2a51249e339714b9389ad8cb1aa53d55d270deadd2e5b4f0448e624a8923cb6de5,
  0x2f18a4ac4f5713e527b1cbc87598b1a974f11cd62ccaf112ff419bc609127c8ad9f2cd0cdb1b165e25dfe90b46824152d2bcb195e6f163a3aa61bcd150947a1d,
  0xf4fadcbe5a24c96a86d11bc50ea6a392d9ad3c2848932c8aaf09d5998a1cd42114b1d6c734565a5f4a11bd158ccbe1213521f3695a8f4f09149e86448d662943,
  0xd1b0d12ce0a90cacde15ba09229d12221526451bc6296256875315a237cae2e1a237869484d144cadfe831524a53d02e9b67aa593a8a1bd4f5dcb1a9e8d86f2f,
  0xa5272fc269e1fa2297c6f1a225d230105f1bd3a3f6a3252a653cde84b242f849c9d09a7a572d9ec5c4f92232c5d554ad4a69e28e9d27c931662453a66d3da240,
  0x5f2b127431962fd3e4e109a7a0b27216425211669d13a9766b2da277286b790e93835322a5c9d2f95893d051952c2855a2532745682292588be68c9ca996be45,
  0x2758251c934852d414ba4251ba7b444254a58ccd52c4da79bc2ba328294f0b1a0a0a52a9e5d6896f06b4ad4b5294b43d3cdf2593acc4495a4b89322596598659,
  0x29f7f26262ca6124848968cbc5696244902225a3270de9386f34513250179e8379a2cb1344f4590e90b252364551d46e7a87a78932448119b0125690a3a96a0a,
  0x205134109725a7a
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_8 : ClosedState 218 (0x6001008000000008000000000000000, 0x2000000000000000800000001ffe002282000400000000000000000) :=
  (br 65
   (br 79
    (chk 8 3 2 1 5 14 (p512 [
  0xe4d25b1627ca6aaf7d858abd2d465171714f2c5824a98a5486aa54794f46bac455d82549f30557905021bfd631515937be4933e8c5242a92b4791fe49ac4d31b,
  0xaa2c7f8416573f57c579fe379170790837c1e4a1fe95ac4f98a90514eff26a2dd7c9acad4f5ed4393bec4ba3225d199586f3fc609cd351f23e5353fce62a8b13,
  0x7d2bc5b6777d63ca892e8cbfd6253824eaa50c1cf94fc9296d530520e939fe1f473508b18c87f9c4c11933886a6f1760a6b0a134eb29a866ab4b17f87fced078,
  0x4ac6ba4e1a4732d9fe9720624e56d312714eff58c64254a1958
    ]) (by decide +kernel))
    (br 73
     (chk 7 3 2 2 6 16 (p512 [
  0xa27a7d1bd2a3352e424216be239f46090afd588cd54b242747d1a4852db3c3c87d52c6f8291d8c85d628962c5aeaf0fa076b38c92e8d92b52c4a8143e91d9317,
  0x8aa5190ba2547d509968d8952146692230c94428cb839f28d90344c9dc1cf946ea27d15f183a151c95939af0982840dae32d1592a125092b273fe32b134c19d9,
  0x41c83cb44
     ]) (by decide +kernel))
     (chk 9 4 3 2 6 18 (p512 [
  0x3d2e574a866b24d30ae6b95e66857acd9e9510558a7516750a17d9662cd163ec3e99b051666b018d5e9f9f4858299a910d6891f66b8d69520a4a99a48a2d926f,
  0xa11f650ab496cf066b3c7d1e45899a535690550b251e23c3e95225caf3fc50c9ca91990581ac41d9a208b2b31290c4df62b4c1284b39db3c6499e2f84b16cc93,
  0x388d55790a21566b119e1c4fb0515a2bd9e79508ff2cc7d2bc3ed5e5ed2f2d07fabc970515e4b8972ccfa4aca668b3d3a1fa0e73b32d2d4168e4b14789a56588,
  0x47812c63574ff5690a452a459324cd488d5459a4648c934c8a1fea38ba7cac5f6192ad0d72cc4558beca93459a19289ab4fa344d3428b3166611f4cb6a8af1f6,
  0x62da5cba183950d717df612e489ae194ad3ebec4b96c8ca2e8e5d0d5489164b90a18b262e63056c84cd344f25490a236549f48508392d4e6590a6333c12e42ad,
  0x8b349d4595c20e939f465648ad2077b0fa1855a60845ac92cc91890523caf40c4b565961945788a569aa66a448523683a2c68916aca74c98531850729e9635e0,
  0x3284a0e609f27e916324c13e48ba8a3aa73e92c489ae3e83ea54916482fa54912e94b0c239873509a24b0e65b4b84a95a7d2444a9228c819cfac4a55fb150fa4,
  0xe63e91e2d88f35ab489b447fa4e45996578911c54e1a279214710d129e5b27192fd1ab194787133491144d53584265a81d1c6090b196b8ac8c464a329512a8b2,
  0x3ec8b1f69d0
     ]) (by decide +kernel))
    )
   )
   (br 83
    (br 79
     (chk 6 3 2 2 4 13 (p512 [
  0x19340c35e362575f938e6629527b22e7f8c527628953214164e8d90765bec566760c72f65a367db4c3d87d588b10f66113df6699e43ca8415a7934dae45dfe8b
     ]) (by decide +kernel))
     (chk 9 4 3 2 7 17 (p512 [
  0x9928d867475fab10651e54a6491258a0464828c5d073fdf67b3085886d4a92f56b2436a847db14294896488ea9542fd04b979f683b4c1fea79acb152a062a8b,
  0x58c94a91ac93c560ec94b9ec18e963fd07355f61f71b3f5923ecca1aa35a84c94088292ac93d8c518c319b446513aea2e839f70913534ebb2125e7f8ce8ebf49,
  0x3e1b1ae691531d58c644864e8b8d5544baa9290a0e24aa2b17fbec959f66a95f3fd520f48558c144ac6d938c24ec4b5834164e97a072b8486b2c47cab4958a8,
  0xd2a30c1441e02207274a8c240c1b2a6a8c1d12c92c4f20ba79084cecd27cb04810adaf9fed50ad1746b839516b823b0749ebe7fced2595ac420582485aa4acd7,
  0x6839f7290d64b5028393419858953052b47da564e0a5d7e4e95c9515838af9785ce0ac1d7c8da572f23a3c24e52935074aa259211224385939048118440a4240,
  0xd1023cb2cc639896b114a49c40a953a22495232aa895225fe578812560aa511e44895175055284b51e31975622c50a1a4894e995f61ac6b8d632ac498a7a4bcd,
  0x4e9aca215146cd69dcbdaa232d56492c41d4a6abed02d318a3153b6984f2cd2e24497314decb152978fb8992b6b849c2335bed964b87ebec23d0250b543c9427,
  0x223ec63449034bd070b7ddc961741f6563e49ad2d2ba7907b192e5e57dae6b157afb3e5789122a83a56578c55647d9d92c63979cd4a0e72f35c4893ac10ce428,
  0x3192e6b0d74a8470c2278f2829bc631aa3187e339ad4a3b12a44caf10d070ba4281e5132ea0af9354c727529171aa6f11741479529926340bec258794a91b2bd,
  0x11c3269605d82a94c937850b54c9
     ]) (by decide +kernel))
    )
    (br 69
     (chk 9 4 2 2 5 18 (p512 [
  0x8b312a50a26fb7e86bb2450ca6322270b3f444b251d2855aa51f6c5378d72169593d485f62860e0c298a551d4855aa533da648460a84d314269ab47dac53f15,
  0x9da3d6658a5495a3245e5a9492b3fe769789522efb23c8bcaea62bd4b0d8951628f14b94b021051e50d0cfdc2ab5923347b174af244c11194aab42555ecf1925,
  0x3ecfa478e2b114a58858c2ccf96be4609f28598a1b632930da4a59a62a054210e5886d59a8458a4432a6292a021b5421746b4786b44a945054b1f70b12f67c64,
  0x91e3ee17171f653cff24d43131962850523883c95f70924a8b8a17da26fd13f2166ac4254af2ccc518af9528368fa29f29225398ccbc44c9536a0f0b4742b519,
  0x51ecc97dc6c29541ae8a57da332130ab482942174ad2382acfd077d91327c569428cbed059092f42e3615ac92327da841992a408cf207168ed2dfa20f2519294,
  0x4e21a8c6438a647a855e4f98acd07b1c65a50825a567dc5c8f0de448f7256493e1bca9841c6626d4eba1aa94669ec66a7c12b434054a4f89f8e89afd19218d5,
  0xfa26c6d22182fd1b40faa12130b2bc7e8ba4552852acd0efb34c3051b4854a67c152a61041245921953a0b25741c17d02438873799d4233c92a2690a860a067a,
  0x122ccd1908c55b50144c64acdfa484908ce3898232455849f4578af8d9666d0da2bb193ed6662bf54229414b3d57982fb34c3f54ac94484d1746f0fab31662bc,
  0xa1c9f205f60d682a3292a94811c43295e599fb7323a845092a4746b99647579bc50d2b8594f1672d4f636465fac92da8e8c91bcda45d4d34c8ca2e688fb89d76,
  0x59a166ba0e7f98231a945e43352887167136a8e21aa5118c57
     ]) (by decide +kernel))
     (br 73
      (chk 9 6 4 3 5 18 (p512 [
  0xf94ab12398a608354fa488b14ac771b42c5995242da2304fa2123ecad0baf91d4235c298963ec2cd115239922cb4b81427d2591c9708e6b95249d670b649a677,
  0x2d622559e20e8e8f941e0a242a58cac5421e4329ae50b346d12a7e99a16e1206c4f61e2e530362c4954e4732d88e7d6481da949569a3c5992a3694a1f2598b3a,
  0xcf20268d2d662a5962cc658e2b98b6b130459a443ea9459a54f213953e5aa51bca914a1592d4654153daa60acd422c44e90ab332d2f130b34e866b451335c23b,
  0x47b8a92d9085d49c618590b1f60aa56b8a91e4d3658d710b59952a10fa5883eb5c6f9f952c90c91bccb11d667934c588279f46d648a11f60a69a960e95152294,
  0x4fa4387d154872946d3046a9832d109a786723c654215e2848737c944e8db0906f428ba7d8289f21210e52c9192609a3050c9379b4379ec579827934c648b132,
  0x5598a938837c9cc50cb4b5215993c52984f22bda61666593e7d1c4b134d2e1c4851393e87936acd9216c292a4258f27122e59c0543072128b8aa2c5015286f4e,
  0x42959250d3e72294972e885304588b142885928a52be0220a64ac4e25b22e2bcc124aa4ac64e34ca3a4f03474c30b07cb24a15898a4b6b858acd967d0c133ca,
  0x4292545e923b3286f2c480a744fe9e175393246890a6a8ee4a658285296d0b02ed50f20da7243c0542212d70d25b4bacc5987c9949d3c8b34b9a6cb14f2d92e5,
  0x556492e1c53a368ea6294a60a843690a1aa
      ]) (by decide +kernel))
      (br 79
       (chk 8 4 2 2 5 13 (p512 [
  0xf0fa4e92b050de9765821a32658c23eab4b1197053597b34c318d63d90216c63486de6112a0b721568ad2c48165c9c21cc59a72156962977d9e4438af2b5aea1,
  0xf43ec14c18386a94a32d0ead2a41f553054f429475569272b59669a2f217d820bed1914a8cc9435cd145c757d8d114e0e9558a5c184ff40cb60c2ad224f6354a,
  0xa9828938fa65c1420ad72bd4a658c15055a9513a604cb1d55a095569ed4a32d52254d339c85f66f0938c28cab4f635d690d52706137aa4816581acdead2b2cb4,
  0x5b4243e8913ecd76292a46d3aaf2368593b4fe424947d3fe5ead1355787da548299f346b33f29f2f2d8fb39cac484955681ed4a40a55ae12aaf1f50732c21596
       ]) (by decide +kernel))
       (br 71
        (chk 8 4 2 2 4 15 (p512 [
  0x9aad4a9ae1e49a534b8ad2a45287dacd224d089318a9424da3b19e7ca0e4097c424918395235a542f9221d8a5226020791746236ab59e1c491268d540985927b,
  0x4a4bcd520e7d99f2156984d16983999a3693a57952531844e98a688c26792a790c239b4e0a194274fd4a8e2b11a20f3251d55a829526114a67a0e0791646d929,
  0x5d1a42783b399d55ad30d231863299ac358c65a4f94547958b2c5792e4b28e40921064815299e20468a544d298a9308b12924a9026794c613c81b54a3aab4c51,
  0xfb05f529624a83f162409844a8c6288d27d6489d3c9131a2634b96c8092a19e5f08c69588289f4613a885992753c8ec4acfb52862a94e60770b06c5331830922,
  0x1f55f46c2f9a21924b97d13318cf2986794d2a
        ]) (by decide +kernel))
        (br 75
         (chk 8 4 2 2 5 14 (p512 [
  0xe49c6789a0d89e6891c858fb3454a4e8d158b5c1a6269026abfdf62c4d12a4d629c1d2a7b090c9d2f5684e8decd20e90a0aa94090721683cfc6f24aafaa4f6cb,
  0x85154260e2552f14c255217d8e6848954bc7dc860ea508e2f8c63b9d55ad31624fe4aa092b1fe36b5c2964a7f99e477d8184e2d719a90861649626b0ba23a960,
  0x6c2e9ac40c848849f4699e8c25b27a6b649bc939274fd2f35cb135a1c0d3274ec9290f3f4081f9824721417cc61fa0e44c1b16e7e5d58bec9586b12b497d87dc,
  0x40c6b8d55a4ae4318c8b92715cd7298fa2b0ca324c21a9aa3243491cae1a54b319
         ]) (by decide +kernel))
         (br 87
          (chk 8 4 2 1 6 17 (p512 [
  0xa488d32749143b2c3ed314e92ab115a0e26f14a548e258bec7cb4d3a408659ae3d0ea52c1cb332464945222b40f4f243856bed2569a94810fb35d4ac9335127b,
  0x5c5d12abf99e537d81f42c65ccf33bec7d9bc7687236255ae97a0e1029521e2a2b4d514a40a2487308d746c9d21cc616d0b4bce61e497a549d25e449ce56d313,
  0x671754a295920ca3c9f2a5325222445d1846f304c940bec4a9127d8951850264c643c901529020f2a53542d94a812a52a142a51e4814885d0baa520593050a61,
  0x2b4893043e9170ae970b0a5474b72b0951e54b1b0ba509021e522c91134847512a908f2
          ]) (by decide +kernel))
          (br 74
           (chk 9 5 2 2 5 18 (p512 [
  0x524f077d8c114a439f665cb5411749d378354c993bec6f25b498485f21c8187e2b9526090aa103ca94d592c04da10137b2437992870c933996751742ea94fb05,
  0xc2a57d82fb54cf24e050024732c0de299ec6b6493a29e7b1246732d137d8f5031850219ea514a67bee32790a3b26922960e4b49d232908464fd0e48a925327a4,
  0x4b33d754bd921946aa84938cefb0ba49df67d0c293c24908a13265a84c5d4b1914a45ca5092dcc3b938be2d94c49e02609bc529f5921ec19d2237982c90c3290,
  0x9489696250a94cf908a530424e5396ac485a4e4a4a6c906acb52748482484655290e6f29e2f85729a84529930740bec409fa1f4de21c81102fd10258ca5424b5,
  0xb9fa2e231393da1327528b168d3b3f44d09e299eca533cbe276429925f22e3f50a84a774f33d0e21c49e8eb116248a962622a84a4ec94b451d172a4ce42a0ea1,
  0x112b93a7b1710f41378c3a97174b493a6a859be5224e85ca53d24ec393549e9f2d8486f2943797483a17393eb24184a133c8209ac948893b24cf19e4d3f4fa13,
  0x85a94872c453e2e92a0ed53041d45d9698714c3f21e2e1ae2bc04a
           ]) (by decide +kernel))
           (chk 9 5 3 2 5 15 (p512 [
  0xc43dd2d4a790ca3c95a54a1c174b152952276cd13cf31307952992214ad43a85f6134470ca3cbec29344195f667a74334caa913aa11f65093b0910a2e9f60a91,
  0x3b8e9bc2f8ae19267dd45715bed428729e0f88e3086321e2e8492d11461548fa2b43c9d46695a294ad3243e875087d29464852be541589942ba9240919679922,
  0x3f475299949c9f29e86561d6268a423b05f2c521328f27b7d885174790cafb0fb424a6689ee0a10a611fad1135324d71729e9c83ed3d398da161f07665c9e99e,
  0x9f6cf8ca748383d105211e490c645094944cf244c9ac9e42fb529252a2263253ed173c8d6a5648a513ad50a1668bafb24ac940a2445e363d8661acde22b3105d,
  0x265a120cb254a4bab105d144a919cca243134c5253ca942f86a99ecd3c8d2528de817d87d14a6f0a558a42379aa44d258bbeca11aa7d94a37a044087d4246f82,
  0x433539929a2294b13e8cf324db0519e17d1b30672fb02fb550233562294d510267a84529f46b8d23e85d53d4a6f18a378db098292117d250be1a59e7b12518a6,
  0x14f203071b5391ac22ea58996231c6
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
private theorem m0_sub_9 : ClosedState 218 (0x1000006001008000000000000000000000000, 0x2000000000000000800000001ffe002280000408000000000000000) :=
  (br 85
   (chk 9 5 3 3 6 20 (p512 [
  0xa58471354878d78b9aa41517999434cdf6cb0a53549a6691d3566235df27315e19639a965e4068e5fd4387c9435d064b9429f1f20cbacc954a3a9254aa265aa9,
  0x8a10775296238b445965e899274bcde689774c4b387c946b94a87c5ca9a56a18439382f878ff46666fb1067ca7c1ecf95286f3ed02894e8d313a9cb450f45e3,
  0x4094afb262849f66094a456528eabe4e22656df44725a89aaa49d26d50a645a5a56931a99f7351a64d50f5693aa58cd0c599f225df645c9727e1e4a865205155,
  0xcd65b1921e4bc5099668c3cee4d47cc5d297d82294268c3e7a1a23467b0f15e6bcbda61f28ad0555282aa8b35092a42567498f9389a70f0cb35e82aaa7c43d17,
  0x38d2cdaa304b3166c0cd47940884b2ca1196711e5622bc59c9e2629d335754a45d314bc15abeaaa83470b3ad90f98b54699aaa55689743d1352c4f8a11f717ad,
  0x59f29d0f94eb4e3a18284acd17454f93fd132526ab4c2ce6bb794e7fa8e18313389a70f252998f94d682a2bed5a24d854c482b5cd52bf2b52c9c60966262cb18,
  0x544a926a7182989056b9a2539c5622753d224989f2a33048a9824e5f27112b4eb4c57a5698966d513d225152e8e266a154219695b046ba8465a92d52ee504b39,
  0x8eafe416a6425472f95b4c26912504d14a8698e2d744c8287fcacfb44d4e449a2c11f62ab0f6acc4305064a8d54bd96344ba44acd3a24cd113a2e8beb327a98a,
  0x7da5c7c9f731112284ad46d1557e66658ada12d732c509034e8d556cc44154a4ea068a8a556c965e2e645596adcbc52daf1ba38a158d2f0969ea5ecb46e1e414,
  0x32c7da7b0f35c9684789a7ac110f7c92a68982891ae8990551a7a
   ]) (by decide +kernel))
   (br 84
    (chk 9 4 3 2 5 18 (p512 [
  0xf2fb3793141cfb7fab497ada69a7645d1b7c8fb3460b251f6a98fb69926a107c8d47b3887ca064a20afb0d5254e91d569aaa723aa99ae9d8d52b5197fcad3f2d,
  0x2c4092a0d5a2731aa0fb1c9aa8f24caca54624d522ef925a029765881254d139c954a3ec28cfbacc95124a48108955d1b6b9a232c8f344fa715d438b5428c46d,
  0x29d9639a04578e6479ec87928950fb2053a4a88f494fa831074188f4b9cd622da69d85053e4d50828fbb0924d547926204590d67d86a7d4b83547d1e9ec774ab,
  0x3fcd14e4d529c8089d538fa68c146894e82c3d2e0e6a745c43d05419269f50c744b93a479072cc733d90e23caf274658e67b24d4e50d2b41c82a0ecb998cd1cc,
  0x91e4a9134390311b7c9aa509bcff1aaa18f9379ff0f0c3194fab483a261962e6889d1d4d10a76a99429daa6895b556989fcac27d0a214b13e8d54ea9cd182901,
  0xc93b3fd4f054e84eb2c5cc94d16686f1d4688d1aa97282a74688d18291e7d13b4ea9e1e4141f46f2e54a4487d45cfb4ba76324147d214d350a7c1accd1cd2e51,
  0xe4287c91ecb928b32bd2b0520b191a623cca8c8cb8284a48240b2c4158d659a4f94ba754a7d183047ce5257ca04ff29468a5e0a1177cbec7da075520e1c5255,
  0x5c8fb65c141e8ee2cd022c90b191263a880a3c344d658a5cf6655288f1ecfb3e5129d10a4e9251c45788290d1e4ab2c2b9cd064cc83a26878acb4d2e650b39c9,
  0x328978bc3c10c7ca04933281b1cd2eb10cb1ac414951c4d27b5392b0713d926af21e4a197192862e46555414fb0fb4650541b2d6223c839f63ee1e25ca355101,
  0x1bca10e22047132c9475071254a1
    ]) (by decide +kernel))
    (br 140
     (chk 9 4 2 2 4 16 (p512 [
  0x44ae9a66656d5ea556cd428571ad845dff71a593328f0f12f43c8e38dbd4b3fd2e2b6d52b687a94ad9ab4b12f13d8b4cd4b5d12f27d4a6a897d6d5a59a5e6b2d,
  0xd2ca6590e578a3304afc688141427abc872e59e146c133cb94c53e1e4fb2b660a635d5b49717229c8f57b4d4a2cd2f27c4beb64971aceb3c4ba973118234c699,
  0x32cad974c741a39472877d28c1feaae749f95a8620e26cf19e28245a2f6532e8e23acc3fd2e938714ad43cecc5aa43ccf5443c92e630a4cbd3150d3bbab554aa,
  0xa362a8c6b12ba58a9498b1ad506f6990650572a74fa7433ca1418c4d747d388aa45949aa93b898a322c50916aa91e8221e7fa0c9593b43e4a99dbcadc5cbe95b,
  0x6fb20b03214972249983e994b382d756d15e6a972b6b4d4a0ba9cacccb1968291332c5d318aab11420c6b382b3cae869355a6b6a95260d2a0ae4af08bd1543c1,
  0xe7f8690d3394090e2cc65982811f4872bc25d4e4395b6589d98d47496738d6a8b31548b106cb5744585322d41ae9747d91632c8b38bfc319aa22d96815886f28,
  0x2cc691251fe97a93151ff312ccc1b28979f77d14e5091e82b118320aa54c56280a7c2ce8
     ]) (by decide +kernel))
     (br 154
      (chk 9 4 2 2 4 20 (p512 [
  0x5d4a6ab4d422cc6aa869298cce9428eb4c5667e93bee8250d0110fa1c74a1ca43ed437cb3c27e123da66d519f130a19cc9f4b912879337d94343d4b69a965aad,
  0x92b2d433d8cb4fb544f90e67a4f1d10a4b9f6a587827e796594ed50ff9999e53c743eca73c851a24539fe87905331ea95a6294ff2ae528a57fbec9481e6bb253,
  0xb32266b93e97968ff43c7dae4c12074310324d3a274f22547a5c5433d1fe6ba8681c74879f72d69a94aa89f49df212e511e54a1f6972cca70a798a869f1fe0e2,
  0xa74955c8d341434d9641636d7049ce22a93d3a50bed5e9f23a304ca449712bc1ec754223b134b95f2e5f632c92a67012aab8bee0a11339a850f1428289eaf112,
  0x29c9828b94e44e369d99663255663887125e8d87143a84c12555e10250d42af6993f43c50d0cb396b544aa0a20282a745d4b487cf54ea190f07d9a4679d60a8e,
  0x3286a15561e82913415f739037acd0220542284b944882a84e244e4ecd24e828717d9131068e98d6644d828524a34c714bc5c9667b40903416529512628421d4,
  0x30428489599822bd4ef941413d5e60a04a18b
      ]) (by decide +kernel))
      (br 161
       (chk 8 3 2 2 5 14 (p512 [
  0xf23ab930449d293553ead69d044be0e28480d2d5e57452c1d01568ad4944f8793b25e87a0ef930689a972908f87a7b4714750a1252e52af2529d90fa3ab4e32d,
  0xf92c4622c7069fb589ea7c1cc4e99a83508ca1eccb93ac4b9408cb09d60e5227df2d352bec6795e5095aa39622d641d2cbead73b2a8b12e42c5076b7d915354c,
  0x4e54b94a95722753d049a94fb2f213294755e0d6cf1ec4f99f1d4a484a966aa3a43d07c1a955ad3058a52ad4b8ca3c8b119a83509296983c83e95e7141ac4870,
  0x5512535555589f256a0c494d52ea7a2e526aa9e42d90983841a0eb12bd1ea116b32c65a5c83496fa346aa4758f5093d346772708721e933e85f5092905d4ce3a,
  0xad2e45c95b
       ]) (by decide +kernel))
       (br 147
        (chk 9 4 3 2 5 18 (p512 [
  0x58d59da533d2e4608cb52d5553a671d0fb578933ed72296812bcb953907224b992a744aa0e5563a45652ad1038e9f6aaaa682b2a47505d0856a06d5a3cada6a5,
  0xd6d328282bee561ff2b0ad4f6a2ae92969bed429f20e89ad64bd3151d969d8cb0f7251963792e9d10b1d8281e54625dbc60ccc1ae6525cf659a9df63ec7cb046,
  0x97658a743ccd41482b5e7615e60cf465860e5cd657929416669d1fead1625c9824a53a1bc794aa9cb18b1a09494f65282e0df63355d5544fcc1b992eff05b406,
  0x8aa53bfca24fc30502304b31ecab411ae4a982598c12554f3b1ae4aca4fa35c2e9fe5be7e98a85418bbec5bc9990f41a74415fe409e42bd3a5c95b0120acd15a,
  0xab32b4539feb1839538993151cff0534bcd751e4aaac14b6474cd51d5528e9fa727109351daad3958d516660cac6ab4d0f9da8418d06479665386b29d2912e50,
  0xb33c35505839967b07b2cc95a5996b15382556b83a274b0cb154c1255665ad4ed5262c290723ac1a5a26b5a061ed2e14f4b1c506b1498c1454d59dc3cbe8cf19,
  0x9e10949ac573251aa1bccf40a9d3b0528eb58899aa59d2ccb4b95e678ad2cc41ac5054a89720487304af20eb5b3c1c4553e95568ac42c455a08b165c4d3a12ec,
  0x9d3e56b4ac5392b12e479ed5a27582d50a72c4b94289725665ac59a2cd1d0854994639a0cfa2c52a4cd0119e588659c612272b999cad61055598b315471589
        ]) (by decide +kernel))
        (chk 9 6 3 3 5 18 (p512 [
  0x1081a965e9f9fe87a373b6a895a7ccf1973329c4ccf66794a1e54e9719e46c6b53a668f12e2e8ee8b8e883b54751aa527068da7c1e93b7da968a94296a9652ad,
  0x2d7da8480a0a4265f2b57a7c19f2d4251597a8e26667a2b2f51c9687b068d93314e478f63ad1c23d9e5290f4955b4cebe29253a3c8ba8cbc478cf4f947184f74,
  0x4248635ccf4f68e4550551e7ec12529793a829078eabc67a7e1cd5f2d95a9420c8b538811e54a257053552a448950ea3ca95424bd33266d746c7f8cb9ca741f5,
  0xe0e53ab25664a7dae41594e47abcaa9f2894e82e93a539174b2a222d3d11cfbc892f4fd9697050a9d49979cc659ae4bce6af968314bd254f51d23a2ff599787d,
  0x343d477c9feaf4a67a5c8511e4144fa409313450f4cf068da9c43d4e3c8eaa11964f4bab90cb3e44d174c24094243abe3a32c8b3ecd1144378328a26b3ea9c23,
  0x2a1142a717211e7d94e9d82a544bc4ac1d1b4250f0e64aa4d4e0ad2529c41e568d90ea157b543e5594e53352531979fe22b334c5391955e2bf3b4cd3f20ed513,
  0x1ec8b11f2b3ec5197
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m0_sub_10 : ClosedState 218 (0x6001008000000000000000000000000, 0x2000000000000000801000001ffe002280000408000000000000000) :=
  (br 65
   (br 79
    (br 83
     (chk 7 3 2 2 4 12 (p512 [
  0x32760a8502eb060a5885d348697e8b94e88cd24f9569e422c7325a8c886a921e3d9f667bf49ec9d6218f9391d4b52787be4184ff54c1ccf8287da327eac4f27d,
  0x5c93a811a4d50da408a91a5f21b4f60ba553e4b94e8a941cff6ac14b10e6ad0ff398f6344a9348f91542e962690aa69a067
     ]) (by decide +kernel))
     (br 73
      (chk 7 4 2 1 4 14 (p512 [
  0xd2be0e1ed1520aa906e3eac51f0f12e54858a6654b2e1f170a18b9037f8cb878b91f4d7c193b0de3ec0c6bc253382c643360a57982274bfb0572285623fe331b,
  0x2541ae34a5d6262982579a72d1525784eae454ac4af8e92b35caf27e6b95f2584c14848a63786154931928fa60daf2384eae47
      ]) (by decide +kernel))
      (br 140
       (chk 6 3 2 1 4 12 (p512 [
  0xe25d1522c8e5491d2b69723715c187d304d51e44a99e3ebf49d2a46a90f43a3a8d8d7c79ff8340ac44b9f68d9161ad6f1aec156ccf4086b1aec137c1425dff35,
  0x810f64b91d6b9f6ff2d
       ]) (by decide +kernel))
       (br 130
        (chk 7 3 2 2 4 13 (p512 [
  0xa5ce4e698609f3334ee6b0f10f475027fc1c6be7e354858e951404d10da7cc6c50ab325378a127efb2e51d41c5097325408d128483a04ff878ff4fc68c3e6aa9,
  0xe53a4acfb508c14acd4345519a9a7255645793f3fc959fea11f6b9628579733f9a92b23cfb93c6c95a06314d332dfe0da7ca849d13ab93784e942c534d031d13,
  0x35c6f0cb2
        ]) (by decide +kernel))
        (br 135
         (chk 8 4 2 2 4 15 (p512 [
  0x68aa4a99a81938b92846f54c1c9a86d49d022e4a9688de1a5160b71717254b446f1cc34a2d1bc18b121c9e96233487c39a4530a965a77031a69599845ac6de8f,
  0x4a96bf52711d7e952938f6214beff25a238af7ca822f982815894f25b591aaff1f3350c17e9a6813c96f4542b0af9ea2ad791c56b4c554ab2c8aa6260c6f4f4a,
  0x3d9f4855888553d4262cf460d8715dfe1aa589ad023e4b12fa1c568f92be7b3505733c67982815893d6a8d5698aa9513a6a8fa354fd1f29acc4d125a93a059a2,
  0x49d312e52517256450a2a813fe9e7118ca907c99e
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 16 (p512 [
  0x8cb4fb0a9949354c65b1b1fa28d3196c7450692818a93f5624b4a98ec55fe2527ca044ec74263293e61295a4a8db34409fe3fc3890a7fcf5f61ac57a0ac64eab,
  0x27588b1214d59e8af3046d4abed431b099c55f61fb6f46c7ed052d1461adfa549bc1b50e304f93ed3a4aa043a90232cfb4392a1fb41205294767b358b8fd2529,
  0x68dd47ea4eb11355684567e6bd6666c18ae0b6409ae2b13317cd7159b4b1274d68715a609faba9629512758a6a6acf5f62a52b1624cd0156e572d0d5448f22f9,
  0x12a8387eabe7afb408fb5649ec5ccd9ac94818a39587cabe4e45c809fe1f4d14ba8ca11a26b92750ac65b1d054c75295195e3f52795845df240c54852a4ff262,
  0x42c64e62ab254a843195732cfb7e8872c5529714694cd65b1712d588a10e27ebec94a82af2e67a668fb50cd3ac8d528c8baea9ebec7c9aaa1378438d645a84cb,
  0x12a46f0ad2c46f28eb29ecfc2bcb19e99b2740df31522a9aa4ec3895c56de1fa4fc97b7ca5314d42747958c9cd616d9fca6b649c8a9136f1626b56c21c7335aa,
  0x12b4d40e2b12b463b5a6a97081506d607d206d6b12be7a9abec57b4c255429899a3f48f2bccd254a32e502144852b44fcaf93bf4632a42b4a9388c72d588b
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 85
     (br 135
      (chk 8 3 2 2 5 18 (p512 [
  0x145472244a10f668ac5522a854ace0a951f28a8b59fe6f15ca91e467348551e471488673f4438d26f19a24f7ba1a37095985996ba09bd09898d510a629a54e93,
  0x50ea7c8913ed0e0e22a9fad50d6699e9430df3526b1d5249aa2a8e94ef9898757f88e9663d9f29d29d028918a162568bafb44ce63162a1a50a8b16621859ac48,
  0xaa414713552234a9c3999a3686d598b10e262b34874e94e14e71464b14886d1cc93be4a5a74a70e29189ab46a86d668a9464710e28ca9d221c4c54e87f994d28,
  0x2c4716aa447cab23a99a274d5175623e5024646aaa49abf47e97566a10a1c75a2928a3cd6361746729693b0458be4ff5087146c38b34d54887c99aa18ac4c7c9,
  0x414b13ec9e9aa0de0a588a9424c566acc8ea824f5278b86f818d59acc49398a2067a588629aca959be482a32388651967117d9a
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 18 (p512 [
  0x1a4ec52b450a272d18a689a44a89556942c9232a089d8ea2a64a05121e442963152b49d1ec2e8f28953885254568854a94658cc446e328b8a17e8b153c5516ff,
  0xa93f62eb10fd64962314a1578c596d04a09135690b1d8a8cd2b4569aea30fb464d6951231d0ad649a28b8d746cad34562244a38ecc4428cb9ad2a51a67153d85,
  0x4eccc226de95938893e4a596f7da848b26295178f94748e9f3170ba27a671be2ed749abc4651da0a7a2549134864a33410fd4a922691fab12f965575030e2548,
  0xf535ad9211cfd6aa56be6f122a988d9628ca3b4f99a861aa9544c2f9aecb8b12886e4318a28c21a74956ba57338b84e98b471ae414f910c8ab35420d9222c4f9,
  0x7272266a9f68ca0a9d24e2693a6bc7552022a8491649f3271275bed6ada662974f49e56a326a409924ad4f51866be4c9848fd19af98aa3b3d048b264f4706ba4,
  0x760a2549d40a3b2714d82b5e324a4f91467b3548b8d724ca793b243e44ec251393c144e88ba2735488c150bec4293a409ab1938866beca687b3e65b17146428f,
  0xdaa1304692455a2b47b4a860b2499be50542812c152d2b63a2129691651a07171f240c9d0525a9e840a760b1d212205054b53993c4d8a1cc8552d0304d8994d2,
  0x15d40d4b22a89a972d10939a0640e97190f928d3a474f9205423e51d44821a1c8e88782974c9205472a8a1154b7a04c9238fb2328118b4799c9c28c5d1ed3a0
      ]) (by decide +kernel))
     )
     (br 73
      (chk 9 3 2 2 5 17 (p512 [
  0x4ab89537d3551b8787b7fa1562354871a4c919250aa4b92bc4252721f4f1028f45d665cc4c0fa8f5987d3d98213ab3284c189ac41b45d939fe3e8ff50c152b19,
  0x4f2b057a75aa64cd45252b6ac748ed7442c5e2603c5795250b54c521442b2433d66629f493b5e0a1aeaf2363d891599430f0a63e95e9d166d513a3ea2aff03a3,
  0x334ca4a93aa98788511b98a4e7d24f0945c3e93a429524ac945790ac9196254d2578a143caf3ecb5fab115e1f4a7678c7a8e93a2e62accd732d0e19ed50ff67a,
  0x93b05036c9548c919247274a132c5d1ae6488e2eabc8d92732ca196a86ff389174cca12e481c942ea9a4287d215828189d6254d196271a48540cc1494e327254,
  0x66aa4489648952a48db14a70f653b3e1e2e4a910916660d3dab1b21e5399e5160e6b9ec336e2334b9a29718e87560cac6aa560aaf13a2795e8d8ba6584890a4a,
  0x490554992696a9ae1aaa10793267a1f23db3e4e7eb04fa22685262911227d0f6ff62a9c9383aa74a73d8a7348692cc69a0a9d8eae45c93a3552a43883b547b22,
  0xb86f212aea06c79f46a93a8eb3e1efd102c511d46cc24145991e286270f41e4a1b4d53f5171ae5307b668d7336668b9bc7e93d9268aa4368509fe6b415311224,
  0x274a10fa50b242e92e4e90f0d52e8da3aa8467a766a631924
      ]) (by decide +kernel))
      (br 67
       (chk 9 4 3 2 5 17 (p512 [
  0x196267a87475bc18e7e8ba4e53e364b0611f59e5b1f68b8b1938c66b89862966a92bc1b8fa37ab4599ec12a43a38e22cd521aca38d663166a91883939ac61e8f,
  0x2e4e51ccf29612a8158c64d3356061ad331673d28c218b332cf940ac4308b616c6b2bdf6c98b856b0699942fb35c61e8e998633e5192a454b5cb318ac6361f63,
  0x1e970e62bcad2c4284b1b2aa62a2e4ad4ecd78c8b32b44aac4cf1a64b4af142cd255924b45495e508c4569cd631516259c74a187d41592524569cd631923240b,
  0xe7efb0fb17c6e26a31a6309aa7d9620c6ad2c4318e20e33f17c4d27679ae2c4611f433cd57dc651d45c9a8b12fc4dfe2e4b10c638c4c12df6549aa2f15a5897e,
  0x654c5df62373f45c45d83599fe578a1119998dc6f56bec3fd52d7648ad2a4fd304b317c4fd66549fe311827358927678a92de37bfc8b9a23e8ff9d96c1bc158b,
  0x98ca543e48c9a6cf7d8d53ed338d889b54c94888dc4c7b075204f97db3d3a6245b32cd3066cf4a8591f618a847332c9118267a54a958abc8ba320ad7fc6d1908,
  0x7481379274643cb54a92c61e2b4a93a87da36794e4a93ea842a9521f427aa509648a91545733df619e54c9e0a304b12fea933c55878c9414a9102fd1227e9532,
  0x3ec8acf2a4c915a49c633c8488f25d2b4be1
       ]) (by decide +kernel))
       (br 61
        (chk 9 5 3 3 4 18 (p512 [
  0x1c798c9aa1ac7d8d6cf7eaccb94084f21e63dfa7d0ff1fa5335cd12395297588a933c67a0e699526494cd508e2a8c954a0e699f46a902648a92e481219bd1e95,
  0xa8d567972689ae3349faa4324ae67bec64a8ebac64305fa54c3d6633c4ec91699faad2e47f992a91530f4b8d708cb24aa5494180acc54a5c4eae60a35c67a8e1,
  0x2e0b17e8aa79274c522e83852e5a1f424d2d51522bd627d4787db3c974645893a4b99ed50cf4e8f258c3d0a3249d214d51927944a9c106626087fa2efb465016,
  0xacd9213b93a66156564644b4adf634e0ead3447d9a61c4b182858d1e329d67a3c629464e4fa1f63ec1479678146793ed9e588a8bfc67c3daa69274569527d35d,
  0x7478c8af2a5192b443e0a6686c2755e34ccd2c55a45d8a1624ec3d172b4c554ccc185175484b1746f5698a6b6a8b11ac334b18d8b18a8cd2c5339397183ab454,
  0x5a4291d077d89d82ac57219a68a725c992ff548ad15a5cac4668ee58b54cb1ab0787a5c7e95a4b897548fb00e711a2a9998fd174813587d0a9218c7478282a48,
  0xcd521f42e89d409aa6498c65aa522245471528ca8d0ab10fa1a27ebfccf5899613b679fe7109efd1fe464d545eca34c51962471dcbafb32c324b17fc1d5a2741,
  0x3aabc51bfc4e9bc345468144b3c15e7fbec80a155a549ae2bc4295257acd22c924e9282eca4f9c7a8e7f863172af878af1c4a33fe0a1966ba06321f73141c27a,
  0xa30af24a8d9f6cd4e815e2e84bed1951ab419a51be55a28daa11951ab4fa6887db3482ae43792718e0a3c9fab30b38c9a668a8d3a0b94e946b34281194693acc,
  0x2bcfd0f1ac290be609f4414cda79bc8286294c7d415962a566af196912b29a89ac5cff7d8574fd66
        ]) (by decide +kernel))
        (br 88
         (br 84
          (chk 7 5 2 2 5 12 (p512 [
  0x2274d745cc628c53a5dfe1f55f190a25987d4e92e4a89693ab34cc9715cb887a81be41f485318ae39a3838a5dfe32c9112c571f21a8d5489947525c59a75030f,
  0x51bfc4aabc4b83146d1e6911e7f87d32cca4b8ea1f4534ea0429d0514e977f95c2ca652144705b7da5a7d32c7da7e8399705478d732c9d5798c35d0
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 16 (p512 [
  0x1142598be9712e519941ac8b3ecb311651b045990f4594d47c554e244a36b82db3c5f2cc8b1cd427d14d2e89a3e860a5c8f2bdfa950c63886e299164ba750319,
  0x2219d2d5195e29cb9284850965690aa345c5414e7e8e32d22d5a3288b428714ea5dfe1f642a772715e45bfc4595e6791733c67a3caf1c84591dfefd4a8cf17cc,
  0xa2a695b3c96c3c15e5322d3a3e845a747db896418d5a428853999608b504ba9d2cd74568b22b88dab485414c749a388b0a13e94e2b54919caf488fd45b3c19d,
  0x1faa740c2e9969d2b4851027e8a132ca731a3c398d224e2715dfe3049d40a5cc19fe455254b5fa8b879c450822a44af284fa1f4fd1668f2be2e2cdae3284797d,
  0xe33d4e56a2c6b8cd1f64e165fa8f64835974cb15c284634784329d5f2715e47bf4516527ea86ff969094a44e94451502284cb4e9932d0e6659f4ff828fb46c63,
  0xed1cb26888aa0e35d33318ae5da181f4968f2be4e275273f423cba39a84a1995022522bc5425c9dfe1f4ad35d030c7433f47f89e284ff35cb6972364ba143199,
  0x3c348c6114591cd1c95996ff989471ac0e4be572bccf13f1f6828d82c95b419294d93c3ca38ae679278785f5090f33c0d65f1a4ae6791d2f2d4abf45192e262a,
  0x165a3419287da8a57983278a9412824099f3b49e3a0fa53a049fa3631d2c23a2e3199e2b64efb948a343caf22c5392767a1e8f24ea104d4093a3495a9796822c,
  0x47942274a11e8d228eb36089781c3c4ed1e7d9af3310223c972d982cf2260fb35c472799e913ea9c478a78d98265abc46e7e20571938cf4fd3b1924fe8e87d44,
  0x2b4a10ae35a5c1ad3a4892e0da3c
          ]) (by decide +kernel))
         )
         (br 64
          (chk 8 4 2 2 6 16 (p512 [
  0xf8b32bc659e9d1297e8fd2cc6b28c43ca1599a25cd048a2ccd246c45d0f46d662bc7d60bf5aa0fab3648cf19e2fad57e992324692a92711e0ab332c7eae63295,
  0x48668acd31fa57a7e7fce42fa24de3ecd33fd4643cff25c5f20a51a72af8c8699fa16e4f0f4ad2924e16cfb579fb2505b319824ae4ea18d57ec4c5984f1e61e7,
  0x928758ba8c538f950a924894747c4c449464ba0b196aaa4278d6508a14488995e82b04a948b143367e206fd3161e1f55e07a7d25c25abc57bfd4e096a745c535,
  0xa119e379ae28cb36095e89055116575092eb906547942454f9998a123d159285715e7123c66a26f911e693e887a07254ad1b2847fa1e4951e1952250c147d94e,
  0xb3828f925caf89b24a33442c264b4d4ed53346687d28e4e15c87a7ed57e84b9467d35c6d8c87310c379d4519aa828fb378ba174c67d12b454e293b355e
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 19 (p512 [
  0x33130ba7fa2e2fa8c6a9f28f56a2c8c9521a55a1a450a0233aa43e95234c65661aa35aa48092250c651e304ad45a54939351b5fa2be3234d2a488ad53a24dec9,
  0x4666a4444c4c4a13690a3ebec428fb2b548fb1a47db347c8c713568a919a3295a429a4a18d8850ca42aa4d6142329b47d48a3c1b4578ae60bf442c65422bd222,
  0x24e9acf6361fa4d6e2fb1f667a365394c2ce568ba6b198988cd04f9414216827ca8c7ca82a79d8a9304a7a7e6699e83acca735a842e8a93e87c9aa7d44d5e215,
  0x508509aa7c8630d6fd34ab51e12ca9284b33052a2020a4773e48e39ab4599098290749d4628d358ca2e1c4853ec2e8da84c16562bc609aa9fc147d99aa3146f9,
  0xc8abfc38a2e3e9fe7ec4c8b1177faa52e0e24bab4a94287f99e22d2ead35d1222a16e2e8d984fb060ab52d69953590be4b837608a7131f26ac14504d37c9527d,
  0x22860a335050c2689e4359b48634ce68f26a66a2ca291d3e4d234ce63e5133ea5c355a659834e4e7f97c7c9f542a30c1404a183a2a7ea269aa547f9274ed4b33,
  0x1272267da0a16cfaaf12d16cc67e8ad3e819bed2b2571d57a74999426997
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 85
    (br 142
     (br 137
      (chk 8 6 4 3 5 14 (p512 [
  0xd1a31b040a852d87a8339629693048b9aa5a58a2acb633350ff4bd8a0ee573fd2f4585992e52c3e4a54e2f4325b0b21e50a0a0eaa8cb62e166689430f45e4aa9,
  0xb50f538fd9295743e822ef2d4a50fa59490a4cb69fa19cc64b3a5e8790f11d4145d6611eaa4e487d052d50859a5e9310a29c68a826fa5e5c39a9640541c2ad32,
  0xa5d465aff43c87c945295b2f21e574d197ce4346822054e2972d8b9418795328c859790f505299e87c9a34b54da1153538a7accbe72c5166b189345a1e4
      ]) (by decide +kernel))
      (br 158
       (chk 8 3 2 2 4 15 (p512 [
  0xa62865b14478b83bb4e4a4acc52cd174307fa74ee4bd275390140d42122554a160be4a7997318795b131879ff81a0887ccd6b1964594e34d045064f2545ed335,
  0xa4f94e9fe6a89321c9d32d8a40c7cdc495dacff698b359ccb0c5a5d24ff87c9c2cefa7f9311a2c1182a1699171fe59c9c7fc3d8a31434d4e59a04b18ad046994,
  0x32cc1045174f24bcc143d021ad6b48a9ca98a9c3d0140d4ea14ac8191668a367f95399a56102a530453a860a2d3334c42154eff8794f32e2ec51264
       ]) (by decide +kernel))
       (br 83
        (chk 8 5 3 3 5 15 (p512 [
  0xf43c3ca4c6288e8ca2d4a22c6094f405a68c8c14064e81272f94e8934a46094ac52fa7f94b19508d11037fc64d348c144b8410aa65285027c8851e4f9569aab1,
  0x64809026513a6095b2d08e2a966912021ff5b535298c87ec64d392a84ba49d534cd0f4b48b1a240954a7a4e6bb4cf20ff55c778ca6afd4550395cbc1a4824b4f,
  0x3fc8b17c4592769a9414a93bfc4f629a618a7337a0453d5b4c58b0f232a989d21442a4c4f9cd8a244d52a881d3c736990f296a788154eb6a6c
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 18 (p512 [
  0x5e5380a84808be5265689292a0ab5ae43c25cae53d27491a3012630b5987910ab3085acd0e958852cc973c949589dc27e0353a18a7a36d71fb2f1fa85c3e4a8b,
  0x4b8c97b09ea69f29393cbc8284154b0f548a12c55b4a6334f050a2e379a2449561e127b7a52ad9569f4159c94828ad7f8be0be4e9a4792147f93345c3fd0e82a,
  0x2cf0599a064ad4268cbc68882aa65e58c3cee10f97b2d1217d999132f2c434d425890ba0b5c5193e5891997cad5a15146cc5d650e829630f15312ca98783bc3d,
  0xc4749c65a4cdf2f143aca5e53c87cc65a52e328721eb18b83ca7421e9624f4f829bc878879a96243d4facc5e82b31624e485529f2174a3939050de5792b50c9c,
  0x996cbd0b49dae32e5615a871aca0b4499a4e5654ba0b5e2f43152404fd31543969354e462d2443d0c54d4e1e4144e9530f35e9e29eb5cb50f25f359394940453,
  0x149d80a322b4b1a497598c5e82d71a23f65a82881224449ff5b2f9312c444b442fd06924bc8965896b152732cd72922860a17d47414bcef2b1fe2765e589350a,
  0xc4a125e8b942d11394e952509bc508a5315a23150b99a24588f93fd0b49e0229692931a27f95a85a4e97969011fe4bca352a63178c897a960a4d43ca9268c9c3,
  0x2c0369bd4a9325c9d3bc1454882a9529a7951685358c8a924e8968896a1f5b8b8609dc44b448ca1f1749cbc2e9a2b119656a5e2729d2a421ca34e9dca1688c52,
  0x96d4d331fe8bd
        ]) (by decide +kernel))
       )
      )
     )
     (br 137
      (br 83
       (chk 8 4 3 2 4 13 (p512 [
  0xe1f2629cc3baee7cc6ccb0d6348ee4b94a3f1bca287ec9c565e07c2f9bc9718b7906f5e5f252a2a7314f51d414e66a7c92f2c451a4e4c14482bc8b349d2e1f27,
  0x2f193e54f9aa2a51d194d64a50535968ff3ec5092a8da965697c50902a510a458bec50e259a44570f09e2b8e63b8a51dd2a4482170ab320a38be4892827cc54d,
  0x8927a913791c4898a4ea72428c511c3bcbd4a28471464fb448aa91cfb4b862cb4fd4f5394be2aff2a6a08735a4599be5a4d46094b2d7f8c50567c9be5f170851,
  0x2ba9abf438a443e54273093338d6465221acd20e33d3142167b1b0ac9e119338aa8510a
       ]) (by decide +kernel))
       (br 68
        (chk 7 5 2 2 4 13 (p512 [
  0x923356a8fd52848b55522a5a30f1465046f13925cba51d6c4658ac19a9928110a1c49a283150fb0f30993a373525f25568af43c6925e84d0454a9438a053af9,
  0x7926134df2f1355084d46d509555a284569a491428554a8fb38b249788e3148b9feb4cd5424652218b2d688d13549d404fd54a9454d421550a4a8e22cc6b0bc6,
  0x6f0e63789f1724e428872
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 20 (p512 [
  0x4549173888b13c6f5987150cb33f541688b322cd11675b2bb154a86b568ad7f85d2b456b042b9268b0cb4e962488f932477568b10d75b4552a710cb4eaa61e97,
  0x4e92c6c60c547c8f94e94b0f4290108558a03150f2a54a90f4bc97e0c14b2546d2f87a2f471631bcef0b22a52bfd161bd470de792151922c43df27124f0b48ab,
  0xaf3fe2a3f471244951f273166508ae7c94a4992a851fa3898a97c561e8b25a3986f938358df279783ca8460a761e28cc1295fe49ca3858399bca532c3f3f4ff2,
  0x1027dacc37a2a878a9ba91b36a864a3346d2949d0fd4648ea7cbcff8ba14bbade7c8629f237acd9a3992f3e42c4be738b87ea95fe58d1b3fd0a25a37a36b7acc,
  0xe65cbc94a82ff8a89d4b44ec641f2676694f96aa465a2a6892a7187a443a98a4993a0d685c9df28a846515879f282a17273fc2ce1e529ff351fe8aca5f627495,
  0x28a52ce129315e59a052b151f24652a598cb236b1acc6f18271978875786f21ca510eaf2cc379672f0fb15f814664e96c5d4225ea51c5fe14295334b30b3848d,
  0x6afd4f5020ba6f08a1e6ef2f127379f70f59a547c9462cc62966549ac57c2d4a6588115250b347523292a952614aa12c45f1f638a025bcfd5092f84a1c324da5,
  0x53d1724a8bc6555bb89d7ca965e22e9d1a2a57f95e1cc51127629962c4a1599822854b0910e52c961e9312d54a7a1ac7515f0b50868cb53d809013c8772bd192,
  0x1dc505554b64f2f858a10ff358f95099c715487f97ca551a1c7c8a1594d5598ee49d2d8b88dac75b13a589a48719a9e93a27682aabe43989e8bb0439ade9ca36,
  0x68dd4f92bc389bcc1142a306b3e4ee0f4b33e47c966304b319c7a3995d420e64e9ac0ef2f3fcd6a3bf54a
        ]) (by decide +kernel))
       )
      )
      (br 69
       (chk 9 4 2 2 4 16 (p512 [
  0x48a12750e1dc71588ad2cca74abec7d87b0f2a77e9a6a5429430beb32544d4811d5f6714b8714f42964a2facd2f29c7d8b34294eb11663489152ad626a562b0f,
  0xc8cbedfe4bc2c4ba56a7c8d8957e9f6ff3154f15142488c5598629674f82a5e1c4d34a8628ad1c50b1dd0e17562295311052a3abece624a4a8d253acc7324a3,
  0x2e958bea1a3269862966770d39e90b5990b3b9be5e42c928a551821b259a2952ad712f334c4a55ae775794f142378a124652d74f9332675d45c4a99a9ea2e97d,
  0xbec6ace6a725e2e9f2ba538b12149712a4b90b4b95852b5c399632b9684ec6429c938ca14fd336365bc93237312948d886fb14b8c842b5dfa8da9ca1cce2eff2,
  0x28dcacdf2f0da5892a42c6292a2e8f6d70ba979f677398295058ca520ad0b8db5e72af11b4669e225313e45392e449257c8f998cbdae4cd353f47ccb51910ab7,
  0x396a371719a7ca1259a365f2168cace9ca362594e4651b2368488e779584ba1285bf4c13984746c2383dc2cf9d1a623b0aa104952148e2590e4bacc55dae1ce1,
  0x1093eca5c6c6687
       ]) (by decide +kernel))
       (br 66
        (br 83
         (chk 8 3 2 2 6 15 (p512 [
  0x942fd528952b53d1aa551aa711268cac5230f0d31c493d34da204954e8b3294ff0ba1a67cd3d33978a5285ff4d1ae52a7435c6729a7e3614259c9d1b34e1f05,
  0x63194fc94b1903a794f4cc7ea529aa67199783d92afb7f9f23fcfb5882e9623d94d3f1b15a36a2a4486734df24f4fd1e45d2543066a810aa38ac4d20db310d52,
  0xacbecde35ca11ae50a04a53edfe31497c64f93ec44bf53f1715aba81b6332f528d3254b19492f2c5f31514a8a9f2204f9a791534c94a6a58c665e3ecfd454d31,
  0x93bf5333ec3f54f4ce5ea51039a89d24e52810fd7f8814fa66b12527c8fd4ce32204f912f255fa81c64
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 15 (p512 [
  0x593a274453ecb2b305369a0211e36ad069cbca64067a890de87887c2cf98d8f269a854a284588e250a0423a5ea7ca46589ec9df628489a0be4588e250c153f25,
  0x2c34e2a65a072b0a640d0546527a490536ace5e2847908946d4248bed4f1661ec871cd1525df6b112a368b165a2a2cd42811272a4795992f058789793cfb1bc3,
  0xf70f07356912225425993d45df24e4509cccb40844966c94a5051276b966f91f281a0a7ba7864a0a6f0f9378f2a11627cab446498c9d2929a068a8ad2a51537b,
  0x49165a92cd196a48b32b6328a942b10813e535658c53f6933d13a62982488cb4b8fd1e5121e5153f56d5fd42710c9224b319ec6266d54e8b38d8c93c86b40a55,
  0xc9aa2a8d91bba85746e7afb0fb35efa50963198ba7c978a58a8cd21c2aa556656c98a867fdfc46535a8aeb4f143b190e45446cde43cc535a7ace2e15a4d1fa27,
  0x58aa386b4cd152a8c5549ec8c8c125ce24651523952b17fbec7f8fd455ae1f2d799840c9cff183151337f8ae93c6c8294658c2df6254592254f24e9aa2a7eb5,
  0x2a53ccb94d044bdfa819424ac6567172324c466c5d1993919998c18a8a3c9e3622e28e924d32c5099a952368c912712a698a8260c569e25cb3a2e3062b4146c2,
  0x298ad041bd8a858c123915a7858a9e4bcdf515f63215a4a9126f26a7fa7a3cd2c4ccff989319aa2b4124e9994d4c4de7fc65ae354a93e50b2166d0fd9a90398a,
  0x12b4a435d3a32cd756c644bdae52a527c8cb6084ab4ccb33c544bd0b4d5196bc6c1cd396ba562ce52124248ff326a301093492544aa863234cc10daf91a7
         ]) (by decide +kernel))
        )
        (br 68
         (chk 9 5 3 2 5 17 (p512 [
  0x3b053a13a871758a07a50a74c59e84ecb50931480bf4a909d54a7a4a9ed4a274731b44e8db3d18a38a1df23eca9275090ee3e46b4fb4480a85461345d28d9281,
  0x68732446ba94a90aa489e49a4c437ab4a91923791562b5c9ebecda3ecd710e849f63b9666f1a648a02a50a596966a09a53a13a7153be4a9a9a23292a2e7dd6c4,
  0x69a967a2cc296ad1766a688da4e9e424eada36819a2d398966950f2255f67153c3c7da4a23887b24a51bc9887937a6ac51224b9ae519f7270fb648773ecde715,
  0x9e54a25ca12a4d113a529410e359569a2957d9093446f052d246d928a91549a871aa529e435a55661664b53146df64b5318b8d31c64ad512550922688913447b,
  0x29108aa18a8859fb4b28c3f5933d056a795f170b3239676988ccd549538d368cbc809f66a9357e8874eaa64aa512f3c82724e4e0bd033b85d09e3ba54a5b12ac,
  0x1091579fe68a8c7915249d5e7fa1ca4a7239cf5f6274d30918ca2e95206795383b947191a70325a4c4c5658d5a1c9c969a73d848870fd8c9530128c1cc9a5695,
  0x322b4e27ea1c8a9fb3d7d8ad0deb345c4c52a6aa9c57bee4ac91fe3fd016b9960accbe172d3fd036882398a4f1fa80c9ca912a62ab29e9facb09d5488eb38b89,
  0x7a6f0695994e4cc3f58b090f325142a797a4c508951c51b15a5f285ae598ad09a8da32950be79538a108e2aa54530bea892698942a72ce2e2b4388aa3ca54fd2,
  0x49c9f16625cc14f8c14f440c979ec5cbe24e5f34865a7d2f29d225d14e7d8d249cbe49c629e4e645c629972f438c5504969a42e96650c6e
         ]) (by decide +kernel))
         (br 83
          (chk 9 5 3 3 6 17 (p512 [
  0xca744f93a9514a2f89d256722562a670d14a9cd021a4a50ef190d7389bc80a5a1aca58ba2aff4b8712c458a0a9f2cc3e45f4e8e652a0415a4a8a66f38a5e1e7b,
  0x3a59a5e1e1fb292948ca5a2694a4a4a550a5449e5246dfab18aa041e4d22a8de0e22a8ce792f87fac46d414791a53e02b40e6a2945d9487142519828819ac797,
  0x9d12f8ca964a0deb30fd4a9424ba94713147c9fe3892e37a743053a4aa7e2e1859a8c5154bf94c7119e0a25a3162f3d7ca74b11a69124ca986f1ad6638a54529,
  0x5286f4e93e1ff053243e53a4a94b2709d6094a58d2c4e93e4a8f948ce6361229d06f93a06b3252828c1489423f52aa512f5286f4e962978c89125e97033599f2,
  0xf37c3c9595b878defd5296222a69142286625f25e98a02a54a8b105f119f67134d2e0420a6c534a9452a549d1f615a5c96a3625e7ea52a549c55fe77155284fd,
  0x592d31550527a6712e379c52a3e4369314647ecd46d2292d4643f65f351b4d221e13cf5274b5f2a51273f5a62a8e295499e414d8ca7a968e72f0213683e4f34,
  0x2c9c928df0f1a61aa6d17515949a22692f569c4829621b4d3528b156c643793a2745d1e8e62066f52d5a2b4e215b090be4ea0a39922589c52e2a98a0826b9424,
  0x8
          ]) (by decide +kernel))
          (br 86
           (chk 8 3 2 2 5 16 (p512 [
  0xcd4a464aa3e4e24f978979ac4d5417ca12d73787b25c51be4a57d8d315f52632b17f8fb32c9397ca78ba1ab353fcf63ecde5505d3c89a710952fa9497b4e1e91,
  0x62369ac3f4e2d33d8fb25e7f9f7293f4879fe35cbe3dac4ee15465b4c9f1f6379aa710a4f209da5a372f3fca988e7eace02950a68482ac9d6642d1526a52c241,
  0x64c751dce20ee712949da7bee1e0a6b13243b8e6659bc6482f8ba6afb0f297a95fe8714a598969666ba5c8a174bfa9f0f0e28cbfdf61c4de354b1216fb0ae7e9,
  0xa4a5989d1dc7325c9f2f24e9f298512841753e5992514b0997cb41c4699793f19228271aa5d7d8a3c5d0346c3990c6b24e6b9972f378a125c988589d46d92897,
  0x46480c248ca1280c94278f932482399c41c4529ae35e57099786b9c42b379f613e2e3ed1945dfe1f63b9fe71879ec1f93e49c19
           ]) (by decide +kernel))
           (br 146
            (chk 9 5 3 3 5 17 (p512 [
  0x4bf662091378e64992f1c8957e90f2bd0f0b1fa238473f4ce6ac6468b4d4225c4721c1955223acc59a3295166a19ae7d91994a6afd21e2392ad11fa36a8502a5,
  0x4597859254a987acd2250cd72866ba5aa912743d222752d54acc2395f43c4ac6d527768865a9a969f70f0af9691cb48b3254a3968874eaa496b4c4a8e6565295,
  0xb33d8829674f27df224c97266579264fa84389fa269411f6a146652958aa044b424ca6cb4ac24ccb97acd522894f3c90f5e43ca33812167db5d010438d63d93c,
  0xa1d2e9d03f4985d488672445d4a85f4e86f21cda3f4a9152771c47e8e2534b34a6123ca546b996548a959a752e32c950e242d333ec489ad2a36d341b53a5492a,
  0x50f1d52615522344951bcf61dcb3284fb0961dd663dac43a9f66aca6622c4a7a72a112f48952b30b393bedf24bc599bcfb0d138c244fa5f190bf170e30f16254,
  0xa7c8870ea3b99c1bc652b9e415d0e910ba669b5660de93244489293f52b15958b34546a9151b45d3795e9112a163152ce1e870ba2c5314d52a9f7da841b4379e,
  0xf30f4b9dc3252a1e46692a1fac41ed9a43aa4948f21e47b66a465e17c6f0d137aa41e52b19a784a85d4bac4268953ca4448b461eb31623a8da12ac92c458d762,
  0x3d0476aa0a9707b58c547e8d5968da3ccc5962c4c90de4fc9d4706d5793e87b2df69519a414d5368af344be1aa8a9b4f94983d9a2955184ab5c2c4794a9532f0,
  0x1521e54f2d694a123c9bd9249c68a5e0a1ec689756249d
            ]) (by decide +kernel))
            (br 149
             (chk 8 4 2 2 5 15 (p512 [
  0x69fa3f4ce3da546ba8c7da1235d2a519dc69a8502a52161313066b094f8bfdbc6b9666f3ec9f8c8d74649f9492712965c24b33ee2a0e72f05f65a7e2e465fe97,
  0xd868a029528437acca6a5a3ed4259a44ea534fd605011f6a12cc4056650b14f21972f4ccff0d519d4254a02953b86896680a5477314375549d3d8809ac5f2449,
  0xfb4aa7a25424aa2690959397e9e45c1426f4a996d70cd84a074f97845e3684cbd22b32aa2cc91649f657c2eac437a5e4d3f4a7a5e45dfa66ca52a2858b150a17,
  0x32c50996c149866b24b11aa4ab2cc10cd1426897d2afb48cc442d3325258cc48b8fd42d276b9ad2a628ee60858885b5c714ccd6951dcc519662b05027b11945c,
  0x9331438902fb2362f962509dc649aa0f2c9344d52f962324d5
             ]) (by decide +kernel))
             (br 161
              (chk 9 3 2 2 4 16 (p512 [
  0x4840c25f2b39295762a8bdb467d833898b7f13d233411974dae9478ba5468915466ce62d25f645d1914712619cb51984cbc126d52c59634509a486b4ac3d6727,
  0xd785a328bcbd672918225e58a4e12409a231e49c248bb46520ca22c24d112d68a554a1264b9414653a629535252b090e64f927176b87f90252a9b5d14738c5cb,
  0x3d27b313052d0f965c2459853879f71752c5440cb2b44af3b842d2a254fd6bd04a8bee2e4cc2c52f7ea67178c92d3e50b15397c24659f71722e4cd177da862a0,
  0x24d17354c99892d9990f1524bbef062a26b9cc3ba5c54eff1797895b3933a5c6424d5248909599091c4fb24440ac542325412bc58a6696bed094a8932858a255,
  0x992505ae192cd5d53d7d82ccd73698b7f05fe170f515f75952c7f95ea693e3ece262cf66a2833d54d4552c7c992d72ce5e2bc5f18b410f9a0a969eb5e67171f6,
  0x3bcbcb14f4589f252b44b5953524a1589f27f8979a95352beca79962928753da254acc4a8e24f566162933fd03a0
              ]) (by decide +kernel))
              (br 89
               (chk 8 4 2 1 5 17 (p512 [
  0x11ec7e8b92724ea7942872162a9e47b0f2274ce3da04de1ec5d04a4ba5593d3cbe0822f17c0bede3594cb7bec21c79508d653d39409bc3c94a49d96a7c261e95,
  0xbe17c6b2a61e7b4e880a1f2f45d268109d9787da2ecb5488123a5c2a9271271b0da4e9830945e5e524cb14b3d97c346728ba9aa91a25587a443a9fa1e4912288,
  0xcb0da3f8481dc79465ae43cbd0346c354c142603273789d14f65c261e32c54942752747906765c3e2e9303d0923a9b4a9529471ad0b1fafb424339bc37a9e19c,
  0x45c969fa8794418a54964dad12128bc043c87980952a124e1fa36524
               ]) (by decide +kernel))
               (br 59
                (chk 8 3 2 2 5 13 (p512 [
  0x27f9292669c92a54c64de1526f8a8c5c241c64e1b62a6f3fc64cdf196ba4c1c47b379a204e9c612a09a32f0a92c8d70f659150d63c92a1629aa832d68c3df697,
  0xd1349d54a950be5285f295f62bc79658cb3e4c12527c93587a0a85bec7d8d6509af09196509af194e8a12323edfaa50a5359ed2a811274641031933529adcbe1,
  0x8a1d499c650f178ff19727358d72bd0f3ee16a506b7d9961f626b262a6885785d414ded73454f2f8d720a27562809acf6404d109caa5a26b1e4a11a2285f6658,
  0xa153c2e9bcd10be17d3a5187317c54942a3276da2a692fb0be7f8da46582cb0412a475135
                ]) (by decide +kernel))
                (chk 9 5 3 3 5 15 (p512 [
  0xfd6765c3c52e627dc652e2a527091549a6859347e8fb216871f67b142816b90b65a9493850bedfab10fb7e86b9f72734e9e1f6588b165d06922a6fb8cca62a95,
  0x4d6a9093ed921ad3351cc958cc4989ae2f8531bcd708e7d8439b5520bf3334b450109e23a04d6a53d82932d84a0b271ae4b62e3791785b2c82a2e7fbec8ba4e5,
  0x93c5f1c9e4969fa2c8fd6b90b465f681528d33f50926b1742c64963270a0a7a6b8ba1659e1ecb14f49cde49dfe1c5678791743d1b49d3efb2f3191fe7d86f43c,
  0x502717da840ded714d926a8fd135960e2b13246f06a9bc45358d52c53efb2f834967489ac8ca5b3105d3f4de22f2f42d0ed71aa2e90b3a86aaa50b43bec8486b,
  0x9379c6623e4499228596294b34758a88745421c79809754a1d47905d629fa812450b091438cd294f9408c53adb43162a7c88ab34a91b529274829d5223144ebe,
  0xd2529d48884c3cff07e7f89168a7497b546a9526f4987c9157da1c978de82926810fb0d782be50298a758a710ce0de714e53a28c8b99301126488f9325198b8f,
  0xc94a3fd5225e37b059614a54b45f6870d26b9f645c6f22ef91052fbec52b2d3a1cc9d2a50e32d26810f66b8ea13952378688d160a75024389a887cb5674c5aac,
  0xa50a6ace4f19c37c054acb304424a91149e3786f6b9d47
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
    (br 75
     (br 137
      (chk 9 4 3 2 5 18 (p512 [
  0x3cb4929830f8c8432747ea323eb04b391e53a8d9e2b44594e68bf4928a52750268c3d0524a97a76a58a7878a52765b1958824d0b29905465463f52547a95531d,
  0x633f08187a74093594153597cb41be5a5ca8c208da51a3d4a13a51acc9529d62a909291cad305fa284fd42cd11fa53a1665946ad96a0a4ed574e49cbfc8f22e5,
  0x21777454319668aa3e5e5261e3f5ff19458cd2949690a5d1cc7e8fd5290aff232429fa66c3c5c9669d49ac44a8b656a2e2543a92b2512d4fc6223c5d46285260,
  0x9f611e634a4714be4e15dfb2d15a15b0ba4a0f171492955a42c65464b42ed24aea568b9fe1cd6508e5d05d92a5696e84aefd25b0b05265e8bc2e5a87c1c84afe,
  0x50b21e1a51942d4a5190f7c9f44f4fa851966899e9d60842b05669309398e920c30b16ca4c665e0bc8cd2507878633f47716d1e4a5153f47d8e24bdfb59414a4,
  0xc91c43d4ea3831b04d215b3f85bf516091858753598c609298ca0ab934546a514e52897a3293d9c37a3ca756b3c2e90a4e93d3f4a8c3d4a5647ea4e3f6332f3e,
  0xb4953a8ad42a8c3348e4a92f3fc8f0c2388ba0ace66f5694e8b06b59825a4ead318e216d4687216b290f4bc8f0fc8e3e52f115569830b115978d3192328593d5,
  0x4b16c668fa42cbc6310a3e92a8f2770f25e878ad308fa7505f5690a6f12a4796616695408478b67f85638a
      ]) (by decide +kernel))
      (br 142
       (chk 9 5 3 3 6 17 (p512 [
  0x756835a941425d52ab51e18235cbc18e5a879e50506b97a0b1925e568d6d533d4e08efd59859a04d125a9592d43cc18592b2572563632472324098c8ac1d628b,
  0xff4994c18d263046b9ed02a78c8d12cc8ca0b2529d52b11966896d508fd3b90b838d30d33f54acb0f3075c83ba0e87a9410c6bccd4a7c92d43c636acbc259968,
  0x262ff1727e3cc950e2849d3eacc999a2539074ce1624c7b102539a2fd13f305670b879490a0a9cd195bf54342e5a14b492046b98c8bb0423c7327d027f92527c,
  0x1a32d1af19080a572d35a7c26b547ea9d462f6d11a29f3543693a495aa4f925344facb133a6a4a4f9ab2b2a2489424ea9e0a1f4ad43aa49e85490489404c1349,
  0x395a0ea55c81f48f2147969cbd5a2b4b925e518c128c56fd0528cb194d6b68398cf6a70c2479724ccfd34e3224ecb1ce5a8793b184b94f931284ad29daa17265,
  0x39a66b86b4f99ea3146d53d92d33c3798d0f43ab424eb624c52a06560f26f33c3792727939174c63543e916322d6a57ea4cd60aba7b7d69cbd0f3f5960d3358d,
  0xd165b4d071a6634e821933495a631a0ea547ae435d4a295339793e1a72b20f17233250c149cd7969a69f1a6cf51899b4d9618c4f863999a6678a533d1992cbc8,
  0x142969f45098c8c8a16989331ccc83c5c1a27d6b87d83a8c40d0718ca8a0268a5733151345961860f250d683c5d4a0
       ]) (by decide +kernel))
       (br 140
        (br 139
         (chk 7 3 2 2 5 12 (p512 [
  0x5a9c5f598b1295f649d3ea314a409923893a3c8c9095238c6a510b29d4a64a574d0cb87a4f319785ca94813164269299a2c4ada7408f2b3588c94d4a5bed468f,
  0x1ca952a5452a1c49c815293e24e472a531bf850a62b192cb949d4e11cc959cbc59887a5e7b2cd4e205ad1e4be25afb4ac9f3fd16b12be126b1324471f4a19583,
  0x7b42c633543f5293254e2f82f9
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 20 (p512 [
  0x5b9159d245364e4f99e4edff2b9683112ab935c47a1e84acc14e4a934e92b2167ea2a5cd3b4950911e67c565611d672f22aa094e598ad4b6930f15d23bfd16b1,
  0x952b5f6478ff53bf4a93d819182848fc4a90a818ada4c3c17502428f28f5989f43d092142954e5c96642bf5265c4349f6c58af4d14e6b8a742546498952b4329,
  0x4955ad797830a026aab4b9518a52747dae60a35c870fa56a8c5c9430554a7c569fa7f8a760852cac426572f3fdaa5489535c510c23ed252c8e24aa12255aaad0,
  0x8ca34bf4a912254cb46d528354a34254e3894259b04fa29481192678fa599ab2f21e1e0a72ccfac114e7eae50a2cc871f45c9826b8faa533d3a93172699016bc,
  0x8a12ccfa33cb92cca905160a02a54ec143d9676a9fe2f9411461754b2f6b8c935c324c654c3d66297674159e164d765a1c3f5520e6a12e933368a4d75150a294,
  0x4acd029514a57d6f33e767d901a58cf2b66b8952b656254d5a490ac92123b9ae99a94848d796cd65e192a72eafb35ccf12735a95fea317242a024a86f2baa936,
  0x59662b4569ccc11f44786b53b24f623c3f2765c9ec64a527fa2c39895a3c5cc265e1aafb40ccf939497fb4c108d2949aafd25e92972a95287b32cb9284348fa6,
  0x24a948af1595814602488d2a59aab44ad491424e9827fcd52952ae412c5718d02b32e8494cf4269229d2b2e460d255fae8cb33e6aa50c1529aa812ccf32f0d39,
  0x996428d348d2465a8612ce67f9af3511639cad4a425251a4539966b9ff354a41aead244a5b2a72c93d933284cb29265949958819aa9c64a662ba8222c7ba48a5,
  0x691b43195d3ed037f8ff33e4e22c6387a944a54d529aa59a042255a3e8d750c36abf4d1aea1
         ]) (by decide +kernel))
        )
        (br 139
         (chk 9 3 2 2 5 16 (p512 [
  0x4d53886694a58a75527b2c693b261e2cc5992c7d92a7b32c258f6fd28a216b1a48da8398c6887b34656839c4a8902518cb528a558992324a524eb195aa65a8f,
  0x70f6a5a7a525622753d5287b14650a94c5ac5fa2c48b62e2a2c4a941c20f9123a9616d12b32821c6568b6484eaa40c65d58acc2e54a18d628b0b932e1629cc62,
  0xb41e5094d4d63fd1632cbb8a8a9256bfcb395996fd1667f87195cd65a1eca51ff5b8783d94b271963194a354a57e8d59ac3df6192409262047b588fb2d27552a,
  0x6c6c59fe3fe9211cb351c1cac992589a2344a5a89f3250d53259a439075196241d6731548a541ccb0e27e992ad1f67f9fab11f63ecffa8996344a598aa4b395c,
  0x4ad2544745817e167d4c44c4e2295faad6586312a92a7a8115b3f4ba97ac493325661f64f8be157ada4a98d8d46ad0a324ec6c5a84b38387d8fa32f5e4707125,
  0x3e4a7fa5694a05624a4518e63a9a2632a4518b92543f2f91d4a17c3da552b286958f6b10fd1f4bea30a156ccb2fcf53e3170b2a60efb1627f93e3595a56cf62c,
  0x87274f931505256a93f5487d27d2656c895fc324be2393d49502d524c42cba5952fadac5670f0be54892acca3305023d8472a449d595191622c7b879fe5d1a14,
  0x14308f2f1bc23a248a9521f52659c1c50dfa2
         ]) (by decide +kernel))
         (br 135
          (chk 9 4 2 2 5 17 (p512 [
  0x73f55a414b3324839962e47732d0739aee2590f2f0e25894ea08b17ea564a24afd2167e9660e73b3fcd72f15a59a1c1a8d2174fd42ac4535fa388fd58a562a8b,
  0xd13553aa918c529aa0b92a49552ad21654ae483952c90fb27552b388e65a9c66922174735899271479ec3f5f63ed4e838aea554929d075884729d66274350e27,
  0xf62e46893b9f9723ecb9162d14eaa46306b648a93794aad839154ed2d0de23beccb1f61cd276798c5686f33c60c54d22b5722b4953e9c44a99258aa54e0d6588,
  0x9a29d5490922a2396784a7cd13886084796823cb4c18a93f92860d65412c52aad14ad10a53f48e204e2b912549cc12555a689dc9f8c2358cb254a54e93e58aa5,
  0xca4aa50eb3082ae61654823ae4a94f9aa152cb10992ac4c9598589c492aa60e12d352767f8c165bf483996712a54e9307e0dc7d4ecfd4f9aa1aa3a8af2d05392,
  0x5d64292fb4261653d1c47aa56229c668fafd1830b10929d25318a17eb2417df62da4a18509859094b5157eac425afb495aa64aa5022c4c924e9284b648ad5898,
  0xfc948290b0ea4eaa4a71faad528859faad13aa94fcb4548368667e91ca952a83150fa8487d184361345f41ca937884bf54142c8494f2524a968791744fdf77b8,
  0x11c3f04d5fa81414715c95a9f13ed51fa82aa413aa93f54a14afd24ea94
          ]) (by decide +kernel))
          (br 138
           (chk 9 3 2 2 6 19 (p512 [
  0x5822d5a50cfd5f0f956a922799b2531c2c508870ba8b5693f23c8b4a9c492aa562284f92da405f27f8f952652ad1f24990232d4aa920e7da4a22d424aac53f2d,
  0xbe4389e37a5e715685b1168490931c2d6629c97ae2989cc92ce45189556596a55481ecc69128471192a9292b39496d23c97c94a71f6228be23e4a0be83a3d2f4,
  0x285027fbed628b14e08732cfad318c29da685db54a29a1bc8b29d92d31c52a283074ad2f1993ac2c84a4a53c9c8094924501c4a944be4aa48a0c954932e16f90,
  0x9ac9792f1ec5d699f6fd172284d7324ad4ac2d4a2ba56b044095afb1f6cb2cd0e0eecf182c9498ad27afb4f852e5659cfc215032f3fc7e8fd07ed6617859fa0e,
  0xac11c4fd03d8c49f30421e7e6083e17590c6428e27e9447f94a8490343166a97dac45c92b23d0b0369c4ef2f12f7eacca72da5396695648ad182988d29525e7c,
  0x2304a9294a764a4c938533d952182a52a596205313fc3055a4497284a8c529429514b3d7da7c9294e84885c24c129d66215260e292ab453a543892a53a3cf615,
  0x94907d0ecc41f61d989230b2d21f5015190e34ccf97c9c92ad2fd2855a304a125e28c252529c4092a43942fb5c87d53418931699933f54a944bccb528855c95,
  0x255684ab054e10980a62ad479ec959f2949723ec4a5f6538714a656ad2e4f614ead51b3c6589897da69f56d0a757e5e35cf73d6985d31851325fa21c009f4fd5,
  0x28298a552f37ab48125e0d6518e26f4a93342b043050a2b4548d2b334cdf3f092a027556860c05432cd2b092b625eb335a862da1c1dc959ae6f202a1c2469a7f
           ]) (by decide +kernel))
           (br 148
            (chk 9 4 2 1 5 18 (p512 [
  0x450eaea6865d0d479fa6a25e4d4c9b09c438a843ed095290e912865d5f23ee92b115a659f29a8cba494908aa8b2e66a9292524cb56d439f884ac4d547ace172d,
  0x72d332cfd12b9fa5ed099f0ba0c24699431ee4e3f49595512b4197a4ead2aa256824ecd792ace162c49f93385c9d251278594192b4e0e33441d5a3e9fb2554b2,
  0x2c5466a26acf4fe8e2b347414d395a069792f838a12e4b32c5052572f35cd385aaa28d0520e9e8d3a1ae44d5a634e86508faad1f665a9c82962b39385c94efb1,
  0x3e8b94ac5ca0e4a9aefb41429295ae4952cdf6fd4590719e4fab44faa434e668190782a4469d5c99a7683a5f2b5084f926812747d99ead2ccb59fa82926b1a0c,
  0xa927e94b3f64a41d2f2965bc7933df6ad33465c144c5074f99e40e5e9d998b3292b6a573b21ca48a2b4a9698c9d0505cda4c89e5f682cce7e41d272a466c14b3,
  0xa51ae369a66a942a940cb7
            ]) (by decide +kernel))
            (br 146
             (chk 9 3 2 2 6 17 (p512 [
  0xb51e4712d3265e5a4651851e7114645a122760a2849596a7e163ec3ecf6499c43343999f2d9793f0ba189d4b49699f7557c20592acc25fa2cc6693b0727d52b1,
  0x53ed3a9f83aa47d8f652e5e8194ba28a324cc9389031ecfb12a5192671849051cc5688b7ca0635d5f4bcba39a3ccf0a12e5810b39699a4f33e5e1f6ad2be97c,
  0x64a051e35c415a65153a65e5b274f8b30da4ea4c8f102489267b0755687b1d53f4a8d31ed3f3eb240ee7db2c8f3465a0fcd73e9054ea9414aa33365a2847d829,
  0x4e9fa25ea55c897a9497a4e7e9ed5a262a52e49317214b2f56c9e0ea70b32cf2b938416ce95b4c699ae9d027b2d4a7ecb65e1a651a94274d349cb9529927b25a,
  0xeacc24b69274ad49a8c1d4b2d12b0a29d82883a84d10c27b1424ec14b0bed4a14a8105d334c638c153eb90be19456c25073188f0a1378914798c97a12fd64acc,
  0xfa7e18d1ea09ed922bed33ecaf9f6314054a42d3f072164bd473f5871ae9f9098390995db4849fa4f649271f709678cb33cc94390725ea1a4ef94f895db58725,
  0x23c479ae388fd4cda72f3eca8a827cc9c33d2f6aa744beb2286d749c93cad9235ccf7d92b50c213e6d2146c99fc24378308fb5d214848e631873519bc42527a
             ]) (by decide +kernel))
             (chk 8 4 2 2 5 16 (p512 [
  0x90f67ea5eb12caab912cf53864d94cb2046f25a44996828df2f165224c68f5989f32c6a9a7471722ce5a69a04589a6932aa9692d9da8e97a944993b3db268709,
  0x3c7da0e968fb7ca7c8399632e5e7da955a41434c9f9aa832b41c52bed721430b294d52e496838d1dae289727b0ee5ca4d6212d2760b2b1972f11e32e5ead25eb,
  0xa494958cfcb1a7e9f7dcb49ca5a518a0b4c7ccb4fb568f91512860a98ccd524bca9599f4808fa6a90718c9793ecb202a152865cd54721d2f13b83847b3656c93,
  0x532c608c94152b37ce49f85289f6592b053f672fb101649f27d8b913ab133e0a19eb92ce734125667a8252d492c49f7d94164cc4698b36ba5628283c144a996,
  0x3e5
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
      (br 154
       (chk 9 3 2 2 5 18 (p512 [
  0x9d25a7c3d4e4acd7254c514e6d3344961e236611cdae66897a94ff33ccd958a7b15f629d0a8b50814ec53693a8f3443eca74ea9a66829c828f369bc7ca855305,
  0x58910794eae5f61e4528931cd5ed719627572fb4a8cd274714fc334a5a6a7e6f47849881698f3271ae3fe069ca6719042d9c8b7f9a60a2969ec9393c6c93a4a4,
  0xb47f82b54d7da9e53a370f4a8b78a733a84812de79354b7a72951427f9975b1422854e87b3c848792849552a3b3197c6457a3269852939334de4eae427572716,
  0xe1eaf196b99ed041ecaf354ad3e59650b34565276591e43c51d24a733d2b10943d96ada168dcbda64ac7321cad91da192780cbc40b35424ad3929c43942a97dc,
  0xb4ee9e8d92f62a9c62996af878a514ea1475733d1f2928a38e94e2b48728e123e5257da2e3ecb91965ccbca71f67e89d29d02958788e8cb879f6a722e8e8f932,
  0x606994ecf255c5177d87321c4c5732e543554f2cb97832c3eecf69529aa791f653a852b0f0c14954a62880a9ccb23cff8e8819fac12bc8f8d88ba4e8dabdf60c,
  0x3594bd296b9965792532ca3b4a1c4791b2bd42be90b21327b4a546a952858fd42e7ea79fe24450dc50b3452a2624ce3684cfd4f494548d15290250c5eb2fb1a,
  0x1430946c958f6659e453997550f29783f5098da3b556ba8c2
       ]) (by decide +kernel))
       (br 140
        (chk 9 4 3 2 5 16 (p512 [
  0xe658a50504f6569bdf649a9c7921ecb6a8a70af2b6ce8bbee52588d324e2c8d69d0af7d9b47d8283da2a6f14a80ab4b14787323ca73fc810f23694e60a4d4295,
  0x3d4e29dfe16487a2e8122aff588c11f452c24cf4ce0a1825ca94d51aab10a21b54a67c14409f52629d5b4945b24a40a175d14b2b69a843c90248a623ed312b54,
  0x74c2a028110327538692a4fa6f0815c8b23e9e54b0524e1674232cb929e1e1660a11487a0b497f87b3045397247c3d2629cb916502b11aa408d74acf2438d64,
  0x5c8a712229cb94e9aa6f1e44064e99b328560927678912e44e90a1ae821c46b16d02c1172cf498912043eaa4af102c1102549723eccb35d1e32cd723cbe0f6c5,
  0x541ae857a4e56524a8a82511c46ab046aabc47a04f21aa891f48f43b4c5688b2771d4a51b046812132b6b9174a4a495ad5256245295287d2e503677da8c3fd52,
  0x65a9c5ca3c3fd962b51e29dae244c12b6a7c7
        ]) (by decide +kernel))
        (br 80
         (chk 8 3 2 2 5 16 (p512 [
  0xb972fb34d0e2c4c566a2c0b63a23e364951d3fd3b14f1b9380bc1cd7858a520f0b3e56205b073e55214f0f1852b4a47cc6ccd12d838b147895cfdf687c2d1705,
  0x38f2314fd7d9a642471494398a735d152bc7d2b4ba3ccb65e3f4528fd409fe5313b858ff45ce67ecb56229cfd1e48f262b11625c86f2f06b62c1e1e1251c4a66,
  0xe43391e14e57a9481354e69511b1e4955395220e808732254ec12a4cd19a23ce6b1162244551f54eadc6e5a1521ce0e5653d50c9ed3ccd9d9ac54c6d0b87a4c5,
  0x11b42c5b15f25129528d738a022f91e87053c754a0e6d757871569
         ]) (by decide +kernel))
         (br 60
          (chk 9 4 2 2 4 17 (p512 [
  0xc9bc2bcfa2c4854e8da930a79ebfe0a0f993cf5591fe732ba27e39a4cff93c165a22c5693a3ed64c9927829aaff0a232daa2be0a459726f0fa6095e5ca4e1e71,
  0x51b13b5295a8da5efd0c12b5962c5f659463154f7271729d1a2568ad698ad7ea1456a4e3da0a9587a9c609aa568d52c43e55a3ed6494bfc289aa6f7d89d1825,
  0x7da950723e1e42c87a02c112632da62aabe0a9512a3e92b2951b25445ab5a60fd3dc9cd37d88907d498f6449a656c9c7d962fd1729d318608c1828aa56c9e5a3,
  0x172568ad2e6067dc2cd34786f24c81093659a26383c3c979028da122bc49d2952c2d964792715ad51a45ecc234ce6a514a5c9826aa05f62b43049e348cb1ed27,
  0x4b13442aa3cc182cb42c62e968af1334bec657c952d858ad698472b452a245895e499f64e4c5250b9529030b49c56cc165cf45ca1df62067cac4ad1315895afd,
  0x5a74910cb529feb13ec142167e2bb07928a50a5b7ca62e4f485b065d1224ea0a60972244d2a517281162ff938ad3f4a48af278dbec13d83938adab4d1398a527,
  0x592822fa2c52a24d114a459f49395a15ac1cbe16cb25e28cde8f0932a88f41c204936591e204ab275c9a61846
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 20 (p512 [
  0xd10f658fa47a36d507a968d74c55f290da408fd0811a6b294cb54a1ec39ab5aafb0931ee4e8786d0b26bb4d4a5183ee4e555c86bb4c488fa551827157c152a6f,
  0x85538c149c8394ea5275723143598aa732ce218aa7344cb3e91b06154972cb24e34c1d1f0513a45bee1e43cb9081549255c91f0735d9a29e929fa518811a6b32,
  0xc51c54e7b28d022e5169d0e2409223ec4e94ad732d5e11b49df2710cb4092325345527d11b699f6388711f44bdf283a4aa7345528582892b2c54854a04911cc,
  0x572579a610248b152546c63538839f6b92442567db146339a9caf93a9462b54628ea1028f0b4a78eaa4658a5134c5539b42e438972931728f0e2a73d89123cea,
  0x4cb5788eb052b46d4e25aa0d3d2b568ad22d4629ccb22c29572428712e4812388b2e4a92b48135868aa4ad3e8b92b42f9ac5cccd1ea37d91d0ea9111623b0b4f,
  0x2216cb1aea910b65944fa35c434cc7b47a1c6b897ab32d1f66bc154a6a8449032d414d71269d57860a94ff0c28f061479fe6b9cd5a1f67314c47ab54e9516150,
  0x89d306820211754a22c6324c398c6498f582a718a658cb38abe0a0f6959f4c11121ed5efb23d473d0a96b9222f99635c93a2a6ba954135429596565526abed1,
  0xfb14a7d9a27d35e0a22446d4a82a3a224b6d751bfc4e8c153a560675291d49cfb46d82a703d24c733eabc45a3c7d87d3ed9646cfb53aa60a1f42323cd151a046,
  0xaa4fb050fa8a9fa8495b9287b93a664cc82a5a5d8d91b2168dcfca4c9c48c949385e2b64a5d7d84496c84a2a8b0ba3a86954a3c42c579fa4efb95a8c4a55a578,
  0xcb4954324b0f0cb5798256d0421e8ab2d4a454fda789d2b64b2d116428732143ec8b3986bc750aa75282ea9caf1643450154a3d2629449abca8
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 67
       (br 84
        (chk 8 3 2 2 5 16 (p512 [
  0x708f2546b7dab47d649ec1b4d169992494a1142829a339225662548908197873378a6c96b86f1aaa12e450c5cd189a4c3f52d5986121efb45c8f188e64a8fab1,
  0x9d6abed1ed3097a16a5d6c968d85b11ec9285ae13942e7e599bc9f8d26a8a585a3c6abfdf610b259bc4bd4f21739379fe770a185a3e26a310b0f4d5479463b85,
  0x244793f2bc93b564346d4a2bc2f21e0bc77476483f50f6a904af50bec648408eacd4747d192a5188a59cc1464885992d72169f91b648c9a19aa6b0fa1730b528,
  0x1ad253061bd0f22a488d687c6d3b928379ac4b8bb
        ]) (by decide +kernel))
        (br 86
         (chk 8 4 2 2 5 13 (p512 [
  0x9abb1914215efb1bd925887eb259b538a8a12946497c37b2d0a1dccb35c51d337fbec6b9bce612b5323aaea846f12a4e94a8512a858d63b8fb3e477899ce1e8b,
  0x3d9e2bc1f8bf171533e87c359126f08585a361ae26214bf0f2ea2bf0e8c851abc911e48589bed66a10de50c633f592059188bab35083eca37e8bac914a58a848,
  0x12ca389972790a3209226f47bec3c8504a2588ed1e3252a428b1295222cc289628f15ea50953ed6618d1e224fac93dc3c3e93f49c7c9c5f615d0b35458c76262,
  0x1f46b254448d66f08f2ccdea30fa2868f2d9ec15f5310ab15b54a4fcaf306371fe2c53a349e4389bd46162b34a8b135439a94519bd222c42998c951621c992
         ]) (by decide +kernel))
         (br 88
          (chk 8 3 1 1 4 15 (p512 [
  0x787b57885d2d2715d463114acb7e8951ec66a8ccb38bec579fe689465c8cb1965b1730f15e519a2fb3c99244c373443fd157e99a8b28d420cc4751f0b465ae73,
  0xdb2c87a6645925668cf8ca2a28c59c6495938b328c4ec66ca0852da668f0f652abc2a8c679658d52147d1463d99635a661ad2b27a78b934445166950cd455164,
  0x9e3f50b9f8c91232724b0b12a3ec643e0ec7b2de6a9923ca2cc112a918788a99cc103e985423ca2c1dd425c83ea3898a3166792851e1f43dc2c636b8c48c8a52,
  0x324358f727117899af191162ccd749d92829173fcd78c8cc3d9192b264bf56624a8b344714b52789c3c51d
          ]) (by decide +kernel))
          (br 100
           (chk 8 3 2 1 4 15 (p512 [
  0x2982a10a58cb5e727d0911f6a35987dbf50157869982a13e87d90f3e4c6358f6b352a247d8fb698259f633d22631ed666ba3c45897a2f290de7d8fb27598e295,
  0x5e4587c8d8826f0af105aa7cc3d661fb750ae67c9466abc717d8711352bc711d4816a90afd0814d5ab2d89a84458af7c9a61ecf934caf2854a294fd0f934d5e4,
  0x41809514c49abe47b31a9455304810338b26352a148ba5e428669fb25404489
           ]) (by decide +kernel))
           (br 73
            (chk 7 4 2 1 4 14 (p512 [
  0xd65e354a7c761e294deb350c6442cd65189d11dcc9fea55c95e2947d14a45c3c5295e608659c9bc2eb0f1580295606a159825a93c765e7fa95962cc85c0daf05,
  0x96b95294657b4c5c8d5ba87ea121dd72a511d45922b38991e2e4bda16278d2b315e8f3c9a70f08b2bd6647814f3fcd62cb2d82a528caf6981dd0b8991ea53544,
  0x455170ef1319e6a91d37acc216314958aa4e84b2c3591d49515425
            ]) (by decide +kernel))
            (chk 9 5 2 2 5 17 (p512 [
  0x533f1971749e164fd0f0cb9fa2f5b49df221ef949d191970b998d30ef0b10cf6a57d829a2e30b147d204cd254a104888ec2d33308953eb2da612afb50a951eaf,
  0x98598faa52166f6590b0a69d3e49505e8590b2128ab1459448faa56989fa321c5162d9a6a124485a1e1d516698e695102629a61dc4e53561c95968b328587256,
  0x3dbec85b4c68ccd72a31223054667972226a512550e162963621e378779c9130b1fa31c6e5a3f4294d53bc2c52c6e32a12328592a0df0b1ed9e22c7b42d4b055,
  0x52832a945290a8d81ca94cafb1e5668f18a11685b3d4215c858f2a513c8f7d8fb22c79232c599b8ea84de44cc2c643b96637c1489a94d30b6cf60837acc8f1a2,
  0xb1aed31f650bf616a50d32cd4a6a973054a86bb4d133ec2e5a67da1442b3ca1354cd4ea2c3eca1a75a6414b7ab2555198590b4ce3a33c99c7686145197db4c7b,
  0xe86a954fd202859fb2f10b058cacc0ac85185058086f59b5c87837984aa5d4214b2489ac828a697c2d4b1350850b543065e7d9ae34cfb0c16a88a6b1f6cf7e8f,
  0xbc14df689ae4c1878b943c3fd9633cff7d8b387d2c2cdf685983138c8c11ec268b91dcd7608fa612cc32d7259a145c8ee73829253f421e533063a4044b4d6a57,
  0x474d530c650a1846795c1d4ba912ea857da84215f63a8a14b60a284fd528a1305aa9518a378c633cb91e4ff299ae45465a167d11d7f9157da16b9699710c2791,
  0x4285d404813c8811e49132c1437857283053448e8ae2a843154399d92cf2017cd6632ea9522204f9355411828dce47ed3c0aa31d2cd61bc413aa730529e1f5aa,
  0x730b0890e49e7b0de33c013c86d5c502688793450a1e522fb102
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 69
        (br 88
         (chk 9 3 2 2 5 16 (p512 [
  0xab8a56556ba813e847d3419b0a38bf42e95e38b1a7d4a95aa18a8c94543250b18eea5050599864dd6e2450a1104577e992104ba2693a8115a15d423da550b19,
  0xc8a55c47d5087e9f4714a88ba3c84a66fb1337da2698c3c15d49a687198ab4a39027f9aa56856de48f2961e4760a790952054aa13987d966953f423d2aad0313,
  0x8668111c93958b743262fd508a10cd499dc852b45f23c509a22bcc6498cd2b4f70b0e6fd3c9c411cfa5287d2934b1fb5d59871568a54cd4b0b32c88b5d14a813,
  0x91c508f204b2ea855e67bec5095e3b9723c850b0e68a54691e5f70f39c2c254ee2bd4e479074acc8a04959154bc955784abee0e8797447a5e879cc8a91541cb8,
  0xe49a0a470af49b343b9fa134d12ea14f2096c74be57c4cb911e6785f44c7dc1cba2394c9995e2be265ed732f0cf17c612e9332bcfa17d0a95508c928422ea196,
  0xe25f0f398256823b8faa18aabc87a361aaa6c3d4331085a881cea32f50c748ba272d24a4aa761f692254850c23e90b490969dccd5a34415b4b2a974631927ea1,
  0x15d205150fb2922e5068a97c949792a528e63ec87cbc959280d502a5cbe2a1f44abee52a11927d99a2ce4a20652509e47d99
         ]) (by decide +kernel))
         (br 135
          (chk 9 4 2 2 6 20 (p512 [
  0xb5931515a5c9ccea354c934c3042953519245f60acd36499f15172730f2209a2853d80df199ca2a85a949d0797e8aa12e16b31cc50ae4af498af172d342e0a95,
  0x458c8d21bc693c984989421fad51a51e732327e9534e65e244d315019974a491e8ba4a23d72136965792d67292648d26f7da870b5289686530a94c926214a9a2,
  0x7ea841598a6f898c112559cbc2966aa491e3e4e649519428a54be2b130f2a7648c91aa64864bed07a98c9979e4f6ad2161cd5a34c693f4978d241142698d51bc,
  0x91e0fd5298a2ba86265d14a499ac305a70519e198ae7953a14528a21f631a94cf37905329429d2ba1c9f2308b341ea63fca72443794ed320ea1978611cc23cc6,
  0xd50cbc5087ec758a8cc4d4a34ca1cbc7ec4d93151922e4c9978b327a5f1dcf21e4c98992518d0b8285c8be1e5f68387e8c66b8991ea505f2e4d62b98a8150869,
  0x29131750534cfa3ca4c828f27b539841d8308753c8c542e0aa533c93579220fb284d63ca95724c420a8592730815088e9057d19653972d33f4691725392524a5,
  0x8ab32e5221f465a0e3f44b59a9485abc16ae5261a6648d72f192358fa1747d25a0f131a6628ee3ec146599e2e9e43265e898ca34e0a294f2810ba1387711c275,
  0x242e94932c408d27fa5e6b0d610c96284651c8a1304af7fc4c1fe16d2dfa1f2c12cccb3e91d3d8a12e9e49291d4cd1b1f58a5793d9aa1705528a514ac532c859,
  0x4bc824bcead3040c4c6b50a0a69840a9caf1eef23ab545c834c82a550b3c174fb0dab95287d9747dbf55e6f02eabe264653528e97a0aaf5388ca5e47142fd59b,
  0x594f91ac7ea161f28eb150b3f4476271920a841a519
          ]) (by decide +kernel))
          (br 140
           (chk 9 4 2 2 4 23 (p512 [
  0x85fb2f19e44a525192f354de34bfc7d85691c6b2e4e7175292b1a62e4d323d4a34d9f2f1159d972ff1928514b173d837cbcff2e452e14539662ccdecf2bd2695,
  0x155e29c50a94814143f49d52ae4af7f8b92bc6f23a6aa0aff8987317789946c98ba4c4295a608fd1a66782691cd3258b934861174ad134478d6d33784a43919a,
  0x4eda659d3c425a72b1a74305b598c153a04539ee5e34cc9284ff5186f2853acf20a276b329cd30c13554e3bb3c5c9666f1055293acb97897a0aa56b8239666bc,
  0x8f2610f23586f609cc474b93f4c2a35288ea0aa68fd59a94c914e8d96664b050a2843e9a634d462e32f3fe52a58a8a11bc528be7fa153a812667e87d534ff828,
  0xd0b52852a93392159206d1f473ae93aa5354d7848cb99c149791e6a82ab24fb20a649bd6640572690a1448a72cd2216628cc239a25aa1ad1320aff0d745cff35,
  0x99cc9786b29dfa8da154a79039528d51959215a4bcf6c908a068c9ae9faa5296294d57ebfcc21c411539979fea58a83db2430a62a5133528f71742a8c0fa4e9e,
  0xa524cb609666f142b9529ac56b0a2bc3196c6f0de53ae6c91f6454de3ed4f44bfc64a3a3065a84c5d4b1315d4d45d34294c749d8fb8ba6634c6f9792d615098,
  0xb49129669810e9a296fd46eda9c9b4453094d34ce64cd0b34d0aa50716b9664a4d314ac94769a6f10a5742192d4959294d4d3952c545686307e7fb4cc922a989,
  0x60a
           ]) (by decide +kernel))
           (br 130
            (chk 8 5 3 3 4 15 (p512 [
  0xa698a11858a1a7255c9c42669d1b4de12b96a9a6d509a604b3d23694a26286126d30889cbce625e7fc6d0a09d33613256788987357a94852cc1bd5e48b359335,
  0x9a4be1299abc9794ab985c941bd96b38d33167e7f86aa92c542c20ea52858a2be167396c749e852a86724999a17352d676785c6c113668e643184c124d426893,
  0x14b2f0de4bce666cb45065e4fd071f6978e6a53265a226cd21444c979ce5a66abc66a12b994c2cd312f2153928e979
            ]) (by decide +kernel))
            (br 100
             (chk 9 4 2 2 5 18 (p512 [
  0x522a50a1566951f6295fa1faa51c543578952847142d823f4ff1557ecbc456827f94e4d50b97cb62625f0b29d1321642e2638abe522bd4f4fd139292f42e3739,
  0x3c4c89a1634c50a8ca78a90a1d44c4df0b0c1858e2730e244a144bda61dc5f23e162bc5423e2a2a70b2da713051b9d889429ed5a3ec37cb51b0daa4a8e899af1,
  0x9c4bcbaa31cca5859bd5a2874725a4252d8ba5f0b1c51e0c114d4260d2b56889c38d3171832f2827dc245095a97c6c6696697cb66a12d7f91f4b3ec6aa5f355,
  0x8d655616ad3040e22fdfd2544cd50b1b27e968de97897a95fa12fb8bf4f91f65988ac2d73979f26f12f59a4c2396642c6b978a6815090b0c61fa947128a97967,
  0x1295fa4bda6a38a9174248bcd4d353ca4609295262a1aca3abd9a0755194e570ae539ecbdcbd5a4bca391e97b5e162241d8be9291e4954248b366a142fd0ae51,
  0xc9f2a3202698e253cbd5b151f62154b3349fa62495662db491c55f2f859fe25b73294fb12f8592d2fd24989c45995f258b85064a368e2a121493244a52567d8a,
  0x470b15a5198c509c51e2b4fd1cd4e29d4916652c95f71708123c12f2bc05fab35094934d0b0c17e9a6a3528525fab342897bf54e23c7b0e24950b17c50a14712,
  0xcd1ae9fcacb0cbc52d5e5052d0f669a82ad135a1abd2b97c2c96946284912955e0c2a53fd5a62d2b24c9110aa53789583f29e5fa5bf52d5986b06f52e5e359
             ]) (by decide +kernel))
             (chk 9 4 3 2 5 18 (p512 [
  0x30fb284509a62d7e8daa5172cf3ca0418cfd979f21bce68aa160e6c12cccd6a99e1423e8ee41ccb5c92f53c742554b250b94292a2aa37b049792aa752c55a693,
  0x3460917529fea3329154250b23b3d172a30b953b3c41d4ed56983599c578de2cc71668a739b5459a6acf19e8a94a1faa52cca6fb18a2c8ba51b4cd750829a84d,
  0x6a9f6fd07ea5e6110c9611cdf0b4a88ec1c9fa0f732967315a85a12a1a53150d67e9398592d8b9fefb89a841aca31454a335222cca34e8ff08f3fcd6a52bccf3,
  0xe9e9ac56a8c56ca451c7662a58ab4c92885c5473969073fc53bec6f166609f32d14eaa9154947396cbcd62e484a9c8d8af92972fb125839f653cb4f22e49691b,
  0x26b378b93cb3c254a590b490c2b95299e2faa50e61e4fd425694b54aad9292b3fd2f2167fccc1cca75299f2d8e8a70de51869968fd3e4ca1d4b90a92d2889799,
  0x8a541af39968c13458a1af317e9bc7e896ccd2a6292c5c91e7f98c8391e7f8d6733281c8c67f90b3994f1cf0b311fe913ca943f54a42caf2e64a0ea952e4a517,
  0x9506a33473314dead1176095a7fa8c7fa9c4ea7a8984889544e1698c55353f4609a273968d12890b1826
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 74
         (br 140
          (chk 9 4 3 2 5 18 (p512 [
  0x213ab328ca913ab906da6a94409f60a002828c13b91ea514a2a54e1e4de73166811923545d599f5422742954ed31496a94b05578429f47721e43d4a4ea856293,
  0x4d2572d5388f568a923c9135927429ed9250ac41823952a8219c615aa54a9cb96983d1131e8dec124e60acd9229452b2479192b31fab9678649cc648fab32e50,
  0x2bc699432f52e9a94824d35291a43afd0de57942599467d5283546f414a134cb91e85a26a943f57296b3c699f4c947a047f8a72ce5a1f45490a8f0fa08f39953,
  0x8cad5325f634cc944cfa6586f274d519e378faa307a7914749d9f2907b1f5aafd59837acc730a1304775199669b555e2cd72142a728c50acc0e6fb53934a48b3,
  0xca43d95249ccf5995e2146494a2ae145299e7f99d011421ec855992554859cbd5e6da683dacca514a2955257d34fa30469b3d3b0512264869cb49dbc834ce689,
  0x48cb3ba4459c04a152869a4479504cf4042096648b24649c4f68f0a7388ad2cc4c48f389227b6483fd0369a16ad3254d14b7d88264923315283c96637a94a350,
  0x2e1ac9159a9c771f645d2f59a8c69946c19886d1e4731dd42a50f23e8de196d31a6a19783b8fac48e616af0da1f566389422a55a1cc3b9bc4b1a641069699526,
  0x62a74042cccf51c4c28259b04791c5f66982254ec1649ec699920e4c97d87b3e8fb1dc7dae54619453b2453946790d651b4c51c2c51aa52228c609ee021ac96a,
  0x106
          ]) (by decide +kernel))
          (br 61
           (chk 9 5 3 3 7 20 (p512 [
  0x4c1d091e4848cf35a0e3cbec5486f324549ac54c1df63cc3d4e2c44e8c9588c959c2c52b4c399c423643404c9354da5393a1a2809b47d324d52c70a81aa60a8f,
  0xc5f634cb3152348ad152b380902389226f64873216d52863594c67992b32e4f21f6d32ccb91269c8ad274c9488e2409726f172d12c61e2a459952c91a2d33e85,
  0x9d90a54994b17e8829c487a9493b3cf2a71226b8a61cd2720ed55497234481041204d1968b632d2d3d24e328a942c411c481504652ccded507385a2acf1a24ea,
  0x2827dacd7221287b0480901599730b52832616b31c5622f26b192245f6b31a2a309cb25667d54c144ed9267858b26522da58b24d13883eb24d1548d533c43d15,
  0xd12616b306f939ae936487dacd9e0e6470e47d9fab311760a0293528c1154529ab0b1f6cf1025c98293879e446dae202c91414267e326521824ed94cb3cc2d66,
  0xc0a9968cacb35d4a6a836c9ca91275994658b5d929310b6a94a588b62863593f42c2c35aa59214acb24e54b25270f0c1599a6498ad0ae24e6f3ec0991229ab46,
  0x2616a5096a45417db54cf24a8489fa4a6f42484924b1859294fd522071b42454c2cfa1122b8c960847155026f13f85b3c2c4ca3246f162559d90b33d0a5f7dac,
  0x45069379ae0fe122f86f2d90a112c14049a0de84cc652ad0d17d9093ed5a5c87dcb5520d6fb7e85c95afb3
           ]) (by decide +kernel))
           (br 88
            (chk 6 3 1 1 4 10 (p512 [
  0x2849693a548ea1f4568fb0b64a3c3ea0e4b482c3c5b3988114a608b3429f4a964a4c47966aca0a848ae5267a4e85d27682cb
            ]) (by decide +kernel))
            (br 64
             (chk 8 4 2 2 4 15 (p512 [
  0xd8724d06b53a8614e731bd5e47b4e5a42cd312d7d9946996660a027d9e429a84284d357897a9cf22bce63ed461d7e8698d314280c2e5a4960aaf15e53b04faa5,
  0x7acc6b8455a63c9ccd75388f154cf3f485a92228c23494e3ec3d6633cd357a4c859a6268fb126b31a649a866a1fafb5050594ae482857c14fb284c1146391a22,
  0xc98da4f0f425152126a9cc24e5d4b43edfad5193351aa19c154e68a8c33d462dabccb0c933cce4b4338c90e6730b1fa5537821f394054267bf4c953867bf4554
             ]) (by decide +kernel))
             (br 73
              (chk 8 3 2 1 4 16 (p512 [
  0x26b86094cd1528690eaa53543499e2a8e26a9bc528e22aa84ba166c114e2a4e6c933c2a4a1252613a8f23ba9429d66689a4da20257b553a0ab2714aaf1c4fb05,
  0x84f21cca15498257850aa4c1538552a4a11f47108ec11cd9214f5b46ccb2b69da3634c8afd2a45395e29c7d1e5fa54b54599922cd4260c2c599a54b0f0716a99,
  0x40e5e34a9e36d31a65486f1e48f6b8a71c4e662412e1654942b366860b4c2a4762d877506166f0aa388a73991317216389a7093686bb4c698aaa7216b33eb242,
  0x1670b0de5496666b54cf1255495e4bca114296c5469047d64b9284af9286d1747d99c2d4a5045092d2854b0b0eb159483a92f5c95ea584877067
              ]) (by decide +kernel))
              (chk 9 5 3 3 4 17 (p512 [
  0x99660859cda6549669134676166913461f2d1fa3ed7253966652725c96705262808da5c9667952824471228fd0a54a678faa310511d9e329923246559a3cea69,
  0xfa3b92c32cb3368fa49464c06170554a94398aa549223880d61bb389a2e99b0110473245460bea335cee2cc5f33c678be66c04911c51e0b35495b3142454c046,
  0x9826f146757dcc5010ea6a8a72596637a84224a11e54e29cee2851f0f7e8c90ca6496623cfa42c657e844d646ba45011f6d196835a3cc92ce1e6f07ea3ce628c,
  0x47d6995e8f0de48872328fab30c140439569311bc8f1f5a64b4b31f60a2e4d10f2478ee3e91df6a385869cb5350ef090ca6a95e5191e29c7723c94861a9a726a,
  0x1599a6388fa8f3ab240fac1244d6448839ac15ed7338df2f3ecd551915094cb5223cab42587d50abce60cccf0c25c9bc489a2751f51e037b0596509cc28448ab,
  0x715a4899a54a8cee2cc1b4e63eaa4591a6538b32cb0b0c5522a4b301072912848a9c51e1a654835ab4b334cde3fc859a66f15df60f4cd15b134a49caa4e2a309,
  0x28cb31a6899428f1135191e11d670501889a217d8963ea52304f208a79358a95985d16654a14538c12f922795190
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
         (br 68
          (br 100
           (chk 8 5 3 3 5 14 (p512 [
  0xb05d4895afb28e35851c055156c947d95f335283f4f2a5304a349811cf2ad0f2af1c51e4951511c9abec3192f87a0e791743c8c6f90633ca947fb54579f54e7b,
  0x36a760a041f6361ac8b8df1349433922a529c4b43390a63528aa79599461544723ca708e5391e6b8ea7928ccd57a4c24aad35c2f8af30692304e22be4afb5186,
  0x3b867478a7284da63599bc1ac5685518ce6174cd33bed461ac1f54248c4ccd2169aa4e89a8cd33b8428f2505a6ad244a12bca3479d415c6f19aa31b56669851a,
  0x9dca723acc99a8c518ee3587729c1dc6b598d2477e8e63f0613ed462143ba8c519e43b9ad666308f1b443d1b1da9cd73c8d623c528a6fb25e8999a3b1ac60879,
  0xa72bc4289c
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 18 (p512 [
  0x4a7939a6cf14e14f416a8636783351537acc8f0ce609526b2a27c8fa84c6e1f1350913624d514e54853cc42ea454a146d540b4c3e83cacd4a1f4cf40a863293,
  0x10632bcc59883d4885ca94f929d9e6a85d33cc52e4af2a4215a2988689728f35d4628c614c46b9e8a7184f217522a5698a91f4d307d8da9d0112d24566a51823,
  0x427507b4e91e3359e528d623ca514a3e99aa3328548ba53cbc23c9a6a8ae5799ea36981bd3a518a33eaccd331489a940fb132bd660d6675194a3791e53b3d428,
  0xcd49aaa280b12a30de3ecf643c47579315189d6990f284d353be4f2a51fe3b96647898a028f28d9e174d13ed130e652df6699e54a25eb32261f546378a547b3d,
  0xd420cad53e451b4411cfd3ba86261666994447481d652d98a027d8599a6512cd24659f669848b2cd397901898319a75110f40d6657cc501ac86315aa8a3291c4,
  0xc244d115ab897229a126b479333f51524a84a2b0711f2b5188f06f48a62af9e8635382d88e6885f3fcc64f4fd4c42f98c7b184caa37d816cee698b3404d72f1c,
  0x7913f3fdf6a303999a79569528f29c119479e4a35694e0de93c3cd37c8d58eb3
           ]) (by decide +kernel))
          )
          (br 66
           (br 61
            (chk 8 3 2 1 4 13 (p512 [
  0x88b17c902a333df641c20a0e790cb69a4e1e24c42ca9599bc93946fb0b140566659f60a9d05c9564e52952274b143ccf295f614b193ec9d33c1945349c3cf2a7,
  0x446f648fb6998aa306108a1f5aed31cc7f99258bed46ad093648fb0fa64b4c5524d466a8689228eaccb91467d8283eb2562a914a4987d658ee6b8cd0df0b0b16,
  0x670829e4c959865b05053e8b909e93be4d158a4c5c82faccf26b8653fc2e4f2a5355f61f6612
            ]) (by decide +kernel))
            (br 73
             (chk 8 4 2 2 5 18 (p512 [
  0xd6bb24379055394654a621a6a736898accb90c21e54e489464c51e2c8fad30a23c8c2488a760c154a204d518252c15622927d141279b42c51e598ded728d9319,
  0xf27d05d1b582a752c1429df2228a7328e22627fc9cfd9e9aa19a8e903510e2f94a465a0e4787333c2e0ab10da0ec611bcca9c8554e4fa1bc519628f11e609667,
  0x5c85cd554a2e53b3d358a70538fb1d4d582a5354f220e54a94cf51b4c1f5661bc1bcdaa95383c9726b28c1bd729d6790b3e4cb2568f1a24bcb947b4c5ca66790,
  0xcf131c1a943994a65a36a71825c94a06d1f6aa7ea9c0daa7164b92a452a550456cb94ad4ecf02134582
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 18 (p512 [
  0xe8d134cfa2e41bd723ec2cd734cf2a5828a4ac4309623fdf64cd926984cda6ad2cd22a515b2f96653cc42c5923254a295a7150c9478de6a8d33f49d52a0632a3,
  0x8e39820cc501379250de40becee795284e90b6a992325228113a204a76a8763e9feb11feb91623eaa428485bed666b8c21cd72549d44095234ca94cd0b8d8d34,
  0xa914e354de2a44ec95f223c6f8381a966b12a6524f4fd8abec54b4d0218533085a3d5a68972192ad344b983b4c49c5f85a2a0faa7d54c922a54cce3634d3afb0,
  0xc2859fa229e42ccf935a671b1350d26699507477a791d5a2cd52284e6489bd923e454bfc1bd662b84b028a1164ba08a37954e62ce72c90ad37b3cea23ca11bc,
  0x91420ce1f9146d2eae4ad35b4c0df0f3ecce3c9a61a7192851e2053afd528478ca2abec79142678ad23cb92854ad339a9c478d17ea4e2a5fe1527cbec359fa61,
  0x6b4d9e8f22a13afd599820d66f14469a44245528f05559a85aa1e47d8a623293a365d35a84cb27a915888f11b509f63cacc10343d431d25e82c6c22c5482c647,
  0xbab95082ea7456996792856214a4e8ca58bec7934cc5285aa1b45499c792370b0d64bc6b56b4d9208ea52b47eb24652167d93a791f62e2a5308de1bd3a0ea795,
  0x4a0df2514a7d829012c492a063224e9ab543f5aa3a8de5897c7d0dea57da74404675293d3347d64902204ca9112b82887c15961ae689ac415a2a8ae4ad6983ec,
  0x496361ad1b494fa2fc3c0bed11be163564e54837c2ca92c4fb05081a09625d4859631d1b64b1924e19f0f1be2619e2b5d46d2fbec67835d2d0ba9a362c4cf3c9,
  0x7d5d48599f070ce6d24a68927858a924abda734b42ea6
             ]) (by decide +kernel))
            )
           )
           (br 73
            (br 137
             (chk 9 4 2 2 4 16 (p512 [
  0x162ea14163a33c286bb090b2278913b8e26f45d3a52d0f0fd1561e792826f10552b1452495cb5922c4a53ca9c2cd02369822ccc1246baa11663fc6f50c5cfb19,
  0xaa6294956e971b0f249cd68d8968f5386f32cb91aaa10f96aa9d530f18a6a86d16639a959233e0a314969fa4bcb18493592a9462c5d422c46f314d518a4954a3,
  0x62909529e493b247ea845095e713e86f0bb5b52c475fa38ae4af0fdadac4a499a2e4b39ac6e4a1cc325824d4713cd2c3e5793cb2c52d66d68a11e58a4766b3b1,
  0x37853ac4910dea108e2a9662d8cf50b0411c6f539c45894e8f3eb24509725789d334cb3145998b414d42c59a2c4e61cd432d26aa4c6c5894b278489114b3f566,
  0xa858e63090b3161223c36be47d2c64ea10d192aa54b052128b86a982614e69629447dcc41d1e67c9447a9717508a528e8bd2d4e0b352c05411c433552a114291,
  0x550483966a73054251d9b16635a574b25e7c93b3567883a3caf14b2751e57c2ca9588733146728c2e4c685c043198462a445c99611c638498aa7893b2d4e7918,
  0x3ba16a5354678de1bcce609aab30a533c8f11e47a58de29636a7081478fd7fac459aa45395259840acc91304f21672
             ]) (by decide +kernel))
             (br 135
              (chk 9 6 4 3 6 18 (p512 [
  0xa4c96695e5c9846f38858ae54918a5c8c271838a5142529726b32452942b11aa2846d398f60ba36b54e3051e54e2741bd66cb0b17c8f236902a70cb589c4fa8f,
  0xcc0ee9f9b4f96a891528a14ec14b154c1c5c8b129596172792846d1d45ca964a294c98b8a1524b9298b352458b2c58966b9849312cc4c596d5324de2e4af0f92,
  0x34cd5314d665a9c698771747353a4aa51ed222945b5781eda65d33d722e45253b1ec60b2cfa494cb52c9d6224e69b2ca11bc84ae452e5e818b969a7f254e9271,
  0x858c75154669f3b0b1a4919316731b1153e5625ac631e4cb489c42c46b649ecfaa70d31cd4e3143e8f293a12c10c5248e63b8a78ce1b1cc93b2cf23da9d25528,
  0x329e3f4c533927659ad4a799d89aa84d30f9285aa8114a798d8b10f2041989e5faa53d8ff1ff3345c32450c0d826ad2c1e50552962cb0ba464c5258c1354b165,
  0x8a7a7ca0a979e4d35296213c348c132d22314d5324da771c40ca911cc5d285aa81032e6a62a92fd0f9adcb460a5e7c9b54a7935871174cb0c94d4a16aa04314b,
  0xc4c98b8610f21d972a1142810cb5295e9101db3592354a582aa42bcf2508509be3a9d14228491149961eccb4e9f41f517af8792a692102798eac64ab3102488a,
  0xce9e9ac45d827921230c143c8c24e9f41bd2569b540e8f62c8e26085d034c13e9f2b113a294296623090229522589e4c9286122c46f09ea88decb3e8b92845ca,
  0x2
              ]) (by decide +kernel))
              (br 140
               (chk 8 5 3 3 6 16 (p512 [
  0x285b39b24b3588a32c57120473192389b542206c941430592d7314a11923cacd227d0fa2ccd72d8d52c54223cd7698cf29454a3c284c12830182acc80b5cde9d,
  0x3c6a0f2488da1746d2288f859013fe3aa507952b565e216a53560aa10a16a901244790c2d752a8c598ba3f42ca851d4154ab1182184c153a4a649661b4618289,
  0x14e5ca94d5053b041fa6b53cc453a454a1e5aa42d520c267a95932f12f0c2305091869a6d266a89831d1666b8ba53a454a2cdab0518a6a8cf3543614a6f2
               ]) (by decide +kernel))
               (br 88
                (chk 7 3 2 2 4 11 (p512 [
  0xc19ad12e48e5983ecbd970b0791a54a1c43d852b33288588f2501cabc8e710fd23a9cb33eb2441ca3238a7644ba3e4e61946a99a52cb47ca0f0547905295fea1,
  0x23b4f32c409f232c4b4fcaf318e2470c63896
                ]) (by decide +kernel))
                (chk 9 4 2 2 5 23 (p512 [
  0xd8549a67b092f912753b5459942cda786c1ad4e38ce4528cd5095e23dae733691b35cd51cc1e566399ac42e0305182a12043587b46c7957a868594259a44fac9,
  0x37ccc7c96717328eaa912559abd9a0a357c049db045994a14a8f8b94ea91aa528cd28c733791ea17e83db4c5b2a454c0450966cd14a12250b362a12250c25338,
  0x97a669da9c3591e4eae4af1723d8a763cff828c129d49969a134ca5958a1b4e7727080a9c8f69cd453bf63acf14218298be4a90f259122a15282054223d2f4fc,
  0x8fa0f2399bc8f1b47d8e9fea182a9423d072865634e764aca1598af2cc95a845cb4c285672d13a57857b4c5ca864f07928c10579732f52b4ccd8a807950a626b,
  0xb193979f34f4ae4e4ae7f090e62e862cb31ae92a93693511ca90b37ca6a28872798083da02a91e451a88a70cab348c943e46d3c8b2309a27d24a8d9252e48f85,
  0xdc751b0c18ea1614f8ea37012e4ee2a5012e4f6399966f12995a02a4837cbc94cae3a8dccc628916992b1ecf21a6a8a3c791ee76122358ce791ee36a714f8d8c,
  0xf27303fcde339ad966b8658ca2ea5b2f479ec28404769e849243f398c24ecbc9e379ad82579091031754f1d46cf22bd461864a7d6992d4a4398da9fa5a11f2d3,
  0xfa13f6090959cbd3d8083f9294b4b46097237a126b1ae47a8c304c2578b93786b19c20ec1358ce4f1bcaf539e429c61479222a4b91d4913fcd6196a71fa7f9ac,
  0x1bd5241ca948c1459866c9c4eaa459cb4d39290738a841b5520de6d0faa130456d3b4ad824ad494b60e918e8c18492918254b4c1f522a18da9c3586b46cc61b5,
  0xa928c92b2c47840c956665946
                ]) (by decide +kernel))
               )
              )
             )
            )
            (br 71
             (br 61
              (chk 9 5 2 2 5 18 (p512 [
  0x23e8c650c348fa48cbda63f4b11e5f634c792164bda7070d383bece61a4b1162c98c8d51623ecf2ad2e54e163250b93cb4c2cd2238963051aa5893582c653acf,
  0x99723093a2a5aa0c2549aa6d1c454a042e8b1174e6248da7d6481f46939902248732a4a89f4cab110946c9d25a398da4e94b7f2be4e83c15f63e4c93ca9c404f,
  0xad24ab30fa1f469568e259952b125a6a8b33ed09529530504bc8e731855a79858334f2308c654ab4d634c93d145482306806c2cd3a1cbc8a96298c6666c92323,
  0xa39021629d2b4d316658902fb0b152501568d31a7014e94c4066a61026a9280d2d5a409bdaa791ae3f463568b34054a548af0a995a829d8412a5f6ad218309a6,
  0x93a5681ea04579529d20e91828af9eb541f52565881388a92cd313e426a953a03385a2acb5783eaa4d739ac46895a309f621e2cab4216328dc617c9a2391f271,
  0x84824eaa43993ab937854a044ec04688c2345f61a22c9666d3790434974cb052668595a5c82a4c2298f46f939ae0cb49c6f0da651e93aa982a7a6b117494de59,
  0x184d10c64b522628cb42d522a47d424611474bd3940c2cb6238cb2bcb99989d04e5338e9
              ]) (by decide +kernel))
              (br 103
               (chk 8 4 3 2 3 16 (p512 [
  0x5c14668755694ea189905037b24a11925096ebf0b26a64c6482992710ea37b4e56a30791bca52455a16c3786f3aab4a5345466b06329d9210b4ee5e37ab5a673,
  0xe9f64ea0a3ed4e7907d4895a14a4ecad0b829154b5f7191059389d2b4b6d307942c3b2774f415662b4a11933b04d599430b216d38394b1bc3cab4a70809bca7a,
  0x9c99afb14a9a90b64a4418c9d8299a4041d59a2eab48129c85a45921224e904cd329b42386f7
               ]) (by decide +kernel))
               (chk 9 5 3 3 5 17 (p512 [
  0x500d8b6fb1e56650b545886f2cca7bed4a2962b195186129c5097c368a719562691f683a4424a36d1d5227228666432cd46cd14e5886942cb1548a9699f59281,
  0xc2a9244415526b125548c2488d6232411ad717dc4c48836c14828e2cd13f29cf97d8d71354b54a1378a0a177b53c83a8479272a7883ae5a63e4899946f42df6a,
  0xa210c531522a492630a929d961b4fd244c6a79ada6508351c4928ba912bc792856227ea90cd4646954acc14c5b5495e5281b60aa9294c6d31e47da85aa2cc218,
  0xc631a4daad2c4d31a6258b12b4c2036ad37a8c34cc610c3e88e36c2d66910f920ead51a845783cab4a1415a6589cc3689e3c99a399626b649d48c8af828d6b89,
  0xb392624bca937b4cfac90c24889151837cc5f63ed513446f2e45cc060a2cd51406260c6b95086b8a6631467112251a0a239e48aab2a158857c4d05061858c614,
  0x90ee3c9a4509c442d220e4f2b3588549a66d0c2184d26b99a792849119a710f25494a20e792a5a673378a92c46928e84a768d98c52c2ca3d3c3194a379744c54,
  0x192ed44fa32c31c64899a43188e5d3b8f928ce241c5992c689a47c9670f414f20ad7c8d1aca325d50ac444c6d5694e16c89a5f0b06134a8cee3346b8ee911f27,
  0x26fb0659666524b2b244de2163086d65b445494f013e81b46954972d10ce83a4f011529139c140bb25978c6a106ab2d3d4899a12c28dae2998c690c65d0cba39,
  0x4ae6268a8c12b1ac76629527ca4531979cc4943b1a2929f4329cd461cca32ce
               ]) (by decide +kernel))
              )
             )
             (br 72
              (chk 9 5 3 3 6 18 (p512 [
  0xf07e14b49474af3c99239c3e162949493aa095a2760a0ee8e94eb32be1e7925ac9077648f2205463d9f6320faa72bc87acc1dc2cb2532b347d5987d3db2552b1,
  0x39724ed1b6496f7d83c93c690c93d8eeb30f6af878a335481946771ac3d9aac90c93e93a35994aa17ccf324195f6649dc4952d648c91ddf63ed7256a8c65972a,
  0x7906b318827b0f629efb07f1751b35661dc7306f34ca596b54cd5081f279318e6153054bd02a707519cee2eacc3792524a2e9c4494a2b382925549ecfac90fa5,
  0xcaf3d8e679079599a6a352818ca5334f2b3166a31f621f270fb1960b4cb967a0436a621b4ee388fb0da654085d1ac8d9e4af5289688294ea69b4ce7717436882,
  0x5699ce32a70cb1ecee44c4ea0e6088398e5e41cf99eb4d4e34d052bca95183586325e6a8de3385f0651e9bd0f609acaf69a9c7b2cc1f865b14de5987db2cee17,
  0x1da74b12765a0a4f0b78ce6b69967033c862a4efb036cbc5f358c1828a5ab41dc74f2d3398ad2746d0d67d8fb6589e6f07db2cf250a0a7706f3c9272f295cbd0,
  0xe4308968f58a75518793ec770a91e93a4b4d724afb568fb274ad3ba8c9282997c4f40e1e7daccf6266a7bec6f39a941ad96508cb2cc7720a6f10f21e634b5964,
  0x47599174f50720f050569bc793fdf6a36a9ec274633c833882a118a238fb678c6790f268943055989693a0d11e97cdefb20a7d9ae59a2e3ed2535cb345e4e819,
  0x31acc4d5131bd0750a8c7320e3b946344fb0ab
              ]) (by decide +kernel))
              (chk 8 4 2 2 5 14 (p512 [
  0x1424a733c3d8c68584ae4ea742d9e6f8294a1f28ea9cd1284cf698d140ca73c8a71e4d71274d4d759a84509aed38c82b3344f0ae37c4c7114237c947fa9df6a3,
  0xdeb367a9c14f272a4c56a99e18a54b54cf1c6721c45f0a72bccf8299b397d83598ab303d5995ea50a73f566cf3c8cb17cd769863589ec2c5668386f67859b547,
  0xf27e8decf0de338ba3ca121f4671759e5286796da665abc35a367d8829acfb3785d2963e8da7c8be7e9ada614596081a0f4b3f4d6d3069659e4378f2fb528958,
  0xd516c6f163190faaf8b64045f0843f304df0513f1bca52fbec336262f96219a34d04f2528a537c3c898be18c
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
private theorem m1_sub_0 : ClosedState 218 (0x1000006001000082000000000000000000000, 0x2000000000000010000800001ffe000000000000000000000000000) :=
  (br 89
   (chk 7 3 1 1 5 16 (p512 [
  0xd29e1e424c7414993064e22ead274c13365af91322755f3f91e4655a570c75bd53ae8992a35d68887b0443d96a73464e34f4332e2e2475d25c5492f1796c74d7,
  0x12d45c44d6793a968da8e63aa654e3296cd496ca49e8a9ab49
   ]) (by decide +kernel))
   (br 71
    (chk 8 3 1 1 4 16 (p512 [
  0xc95aa78ea2c425a22b5f251e623e55e0d6a5475137f94340d3722d13878ad4c4ff295478ba5c10e93d0cd74ada621e509fe992d4a1c5d5e43d1735ccd45a3315,
  0x466a1f2529dc8bd4eb2099bea348511acd54cc449cd343da234c87a4ebb5bc3f90a5da9df245cd126ebb10a5da9e631d06bab5f252889a94d21a56f2941a54a5,
  0x4e5a3291526905296ad33345396b5114a6696aaf938cb26c29e6a93879370ef0f35d5a21f2735c89abe2ef926e4b5378b86d2948554c3695af933466b
    ]) (by decide +kernel))
    (chk 9 5 3 3 5 20 (p512 [
  0xedf2345038ecc61e49c21c8d52b449389391d1948d3ba95a28183fd4ad134e56a1142235a249df3311a256d033e662608d13047fc4d43173f8814c48d35d16a7,
  0x2cd757a6c1a65dbe64e2369bbe5358b8d106b408daf944e3a22e49e563bc74938b56891a176066716a81aedfe26eadd4ca9b4517176468bb4293aa10cb9a8cb2,
  0x8e91ac70eef90ee4958f130d650a0c8b87ab466a8e359ae15b5a92ed17f82b996d116af90d121ccdbfd0c3446f494933b9ac849a2a12129295b68cc61e48d0f3,
  0xd4c32d1aaf17e862bc8d92e45bfe56b91968ba266b88e9dc509b50a1cd063e46f19648e0249c9c89c5c4958e8b9f36f3f92d26f030ee992d5fe20cd71fd164c4,
  0xa699ae993fc98a4630513529aed120a7cc9656a11fe238d64dd0f1ff5512e8ba132324b1565891d955356457a6eaaca4b39168bc762644d4211765a2645c748a,
  0x58cb4ccc5fe8308ecc523688c13fd4a6b93a3e468a2f1d0ba3e56d8491948c713e62e1fcbb4ca34494c14258e9d898c118242499878997fc4cd742882c9cd70d,
  0x4b5c238bfc3e86304490ff4311e6e14b2750e5623b0f988c740c91aa32721c10c7f2c88eaf65849996af6b86598e5f13211c6b2472b68d541ae36d71a23454a4,
  0x46234cd13252a26623fd0f21e919dc2468d1adff6708e923359de1e65d0e2648c2cf1349e3a82a2656d113a57a4e0a568bfcaf3b85d212424b565abc69946ff4,
  0x3face2f92d174de265fe475171750913a8513b252ca247c8af14b471f2938b8109c489112a54c854a349d15249a663a4b64b3111d87a2e52d173586f24c871de,
  0x18e6b15e2130f45cd62cbe437a2f1506b8b88a378529ad33231328b843d32cd7c88b9328d1dd1d3e4b28eea99186b3e5291bd178a9c418e9d2a4ee2a4c7
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_1 : ClosedState 218 (0x10001000006001000080000000000000000000000, 0x2000000000000000000000001ffe000006000000000000000000000) :=
  (br 150
   (chk 9 5 3 3 5 17 (p512 [
  0xe8f54f1f05d5a9a60425d19a3e9f29734e8a1d58e1665887ac72d54243ca30bcc165689a2f4b3345bd45545050d5663a9369715358a0a31cc31cc3db7a853b25,
  0x3eaf6bd0c41507306b66995b10f4ca6c8f19ab32527fa84c1418b52af5d89860a6c69cac599375b1326091ed14b825eb7293fc2e98250c4d762db0f34c60aec2,
  0x67d1d8f2b30e669823058e41497335665a8d32aeadca47fd4daf490c647a8e839893055b2b6235a259c1d5721f476385daa2adc1e52292ad9827cc3ea6574839,
  0x6b89709e308974e974cd59cf441cbdd668a29cd77f90732cbdab345196afbfe7e33d3f698ffa986b23cb3109416df3f3fc2b689c1ce6aea7e56d132269d4ba84,
  0x9126894f4504fa3475a2a5250a64a990743ea29f8832d4a11a259a66b71322e898cb20e91bfc58b1ef248d4718f135cc94d6c44eea590f54218ea10558245d3b,
  0x9f9a2c735c2c
   ]) (by decide +kernel))
   (br 142
    (br 78
     (chk 7 3 2 2 5 15 (p512 [
  0xa5a89fd6ca1a0eb944c9497289cae96a1172658cb2e53e4dabc26cde5a88b2cefe1bd2748d0f34e964690350a9c358991973d5a88941cb54688f2d435a852f17,
  0xad355c90733d1e132cb3eb4c0d6469628b1bd7215b63adf0f48d66545290c48126487a46b33e8599fd6f33c4a596898c4b147850e1e82b3c6b2cd2740d36970f,
  0x15b52cb32e46bb320ba9cb2d134593eb5099449292c51e40d365ca344c8931
     ]) (by decide +kernel))
     (chk 9 4 2 2 5 19 (p512 [
  0x52c4752345a96260a2c5dc0d36970a75c98e182c71b52e2b64dd4d425bc2b6a1224de539164c9746d828974fccf5be46284bf962c712e5089f286a70f48cfab3,
  0x6e26652d13e81ad0669972c48304bb5b2e6a30707d63903131039497219caf2d8ff358c134caf8393f31e272b5090334445a147515e8d1166995e7d17717478b,
  0x51cfc7f8dac12bc9ba53134d92308552d8e5564f3f54494a06d31374c8eac10ba608b14fa26af95a8445a0628d72688ea26458aaa35a2657ae51a22d032aa63a,
  0xebe609a7372bc9ba526395f1319b9ba2657a3c2153e6891a82a9d7654d2718291cdc43e6e9f21e81b3cb199e9ba3c81b5d3f9d868cdc42d44518c2670d187a0e,
  0xe8506542ac4d118ea595f3946ae483a261728bcfc93878c734546609a633caf4fcc11299ea866397cb90c7adaa60ff0f48e261553f34d1e3454e6ba58c748c56,
  0xda4e9bc3d4e35cd11a253c9ca1ab73791ac422d1a518bb40c8b3456a4088296b373fd8219e2fa34b50fac158846a64b52bcc116b3791a6c4993631c6f22e0a14,
  0x6e6919d40c156a689235d4d30fa44ad51a1a2b534e52a70cb3e949429824c88b27cd111533e7e68c3c3e98305418931644c926d146979194d124e67983052969,
  0x72112baa345f4c98256c2fa6f2b2073b6b9969f060a04851f4890c33ea2d6a56d3d2724c99f2931da2a320a698cb1fc449943288127c32cc13ea2dfe22c9f5be,
  0x65c1d1520847a2a89369823e88334c656889f9a694a0a1a622a2e6d5d92919e8345b451a992
     ]) (by decide +kernel))
    )
    (br 158
     (chk 9 4 3 2 5 18 (p512 [
  0x7c5dd55327d0af31c819643d2eb12439468d5087fa4648cfa99688999285d5c85107d9ba6535608f93128d14e99099498fa2e68707116266ba9388f9dc3d3ad3,
  0xea7c93222ccd46a8c7c99e819fe9712e5aa7c3fd32ba8c63fd4e899730f4e8cf2523fd295d6aacb2b69493a9b35cb93055f2311a104d74c94e106990971fcf92,
  0xb52926bac66ec12ce9ba92b295d50d7b43eea525071164ded683a6575b192744d036082866a344972851a3345d17cff58a14c15c8aee25350ba609325ac9c93a,
  0x2cb44a6458c949f5aa7417c4fd5532928bb24e63b2cada6cb91632587abc5389b2653a16a50d4c10650d2df2c713653ac61e5c82ea146525689be49d9770f136,
  0xc43976639fc3eb5e1245ccf2b6959630708193f0746a6b0f0bab5a8a842260e8492b7ca068b9353e49b2c4b91f252e0e8d10735a764da845551a2c5435b87810,
  0xe2343691a9913325678409fe8b8a8ff0b142a4b51ad8d11755b26652b51139da6e5a95b2770f2d44da760e661d2d7b14e47cec9b878cf5a956c6264b51f267c0,
  0x32cff19cb1916d10922e93e9aae42e62a4260ead8cf41d5b2a8a4c5463c1d5b41a4a4bac422c9faa8cb43ea61768b155f
     ]) (by decide +kernel))
     (br 70
      (chk 9 5 2 2 6 14 (p512 [
  0xfa6589698aadd4af626322ec6742444eb644cde84a244acbb67c0c67a06898851753f1961ed113217695a126d9fa7c5d67f1711345d4bada56265365dbe6daa1,
  0xd4459724ec3c9934e3e1326b40c8f1a240d1e2d4b949b0a8bc1c2e51727cd75b1766999f1f16af9b6a9cba903a18bb938bb9aaca9d91329ccf17681b46461f24,
  0x4aeb65955b8798569a6452e0eada2f43b68b547c9bc3c26d4b2256a4c90343da76d9cb44248fa4c88cdd47d266ce2e47d52555bc88941c7d6191533cf947842a,
  0xa1e5563214d03466db7558ae44285d25ec621e94a667e2aa9951535625439182d4b28528a819553fc8f87a64155754cb4efa2c422c672c97258a145566e1460e,
  0xc8b21f173b8b530cb147a7481a463093e144893e86132d7d062891f56a4084ca2c815881327232a2c50d0567be53a9b06188672be88b30d0a25c9d20e41e74a1,
  0x7d22444a0645a643e97521562930fa9f1026386b50d3e27
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 18 (p512 [
  0x586b205361825d95be54256d291ff372fb252063fe1e20e994a5023fe0acb20ab91270745b4ad0f7c90794a8447afeafa325fd6587a0aa7135416fe57c7da69d,
  0x9b2e6fe26d5e2e62f1f4b863cdcb96245d4ba83a148b96a9b90740efb2510ab297545cafb6ca41866da595e4dcd447a6e5fd6681c143692557483939289026ba,
  0x2e4da7ca3c94a0a32c44e4f2330d055991e415730720a15c6d21289905495f281d964e40dfe0eab141489be5032c66d8786188758a0b651d60e57a6c6690f19a,
  0xd7d2c93335414415234964e2ba66dfe1e43d1956e2eb30b182a26b90a5c9d1743d6612cadc15966b21e3364aad83520b27659f4659271330f46517598cb678cb,
  0x21179b9fe65428ea3e4ff204fb5d608a1464c1334d34a5726d132bfa965784d966892e59a264812242646db28bacb11294a9c305797ca529b0b24d8fb055a843,
  0x4902cd57418a3eff82824e971bd96a99fe25c9b144facd0c623c8fbfd2e69b453219e34481338cf849a619e811948f3e467cd6a75d5085a84ba65a259b365210,
  0xc65793f1ec94429251bd03391064276227e57c14b19286f346730f5c899054aad2442b4434532588d12ce2e679fe9743c4e5354bae646cd102b699a4d85da984,
  0x44a931749c2051240c8aa2d464fb5c58b442260a229621cd329b5a89712e8495e992c40ff4b8de992c67ed129284a7e2d6a69b12ea9ace1e1479d2b6971bc42a,
  0x52c9b608c16985ace472182b5a889b34d4b32d32f916a4acbb5098227cf94d91954daeaf044cdd297cab62733711f9ba24de2573f32d2e17133d068549562454,
  0x6391e4d9ae618b348e1e5160ab11164fa9241e0ab5132d304bc1c672cd32588b1918d360b449198ea98c741e126093769a8450a12
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_2 : ClosedState 218 (0x1000006001000080000000000000000000000, 0x2000000000000010000100001ffe000002000000000000000000000) :=
  (br 150
   (br 86
    (chk 8 4 3 2 5 17 (p512 [
  0xe41d17279fe31ccb46909678a9a649f8da4baa49f3e56a33cff45c83a2e7fa5cbb8d24f9f2b5236a7918639170746c83c25a645c06d5c4c96aff1325ab4d4329,
  0x2e13d1b1763863aecd38d8d7405fea518751e1e8f95555d534ed2318f0151e125b47cc3d1328e89c248b48eba33dfe56ca8c4c7fc7e2e3e4cf2272353cd49daa,
  0x3b1d0b57c91f2b689c747cac5766b89f69c6c4fd139d9fe8ba1e25ca1142279744244627a35f226e2c52e55cff50c5d018eb1c6999e5d89f33d1e4ec87be51d1,
  0xd4c5da84ba19e8f46be45a9a695a268092b34d1e52467dbdfe21e89a3cb799effa995f4ad1340487bfc58a3d4e32cff8b8b532ccf069d4eb6bcade99202a745d,
  0x5097645c3c5d91e5993e67a5c2d6a64e9516788a45c32c9e95cdd2311e4e
    ]) (by decide +kernel))
    (br 89
     (chk 7 3 2 1 4 12 (p512 [
  0x748d42a905d3e9363499a4f832cfa66be44793b1d2c4a58cb6393f94a2e43e3f95259012aa479f4cd13a368ba3299b299e8f9474c22c4751f231e3a4f9f54697,
  0x494cd1254ad1d30e96668a50fa3ab35070503f9f5468d851c6cc2a11025886a91a4a4c92526461a1e4ca3a6f47e0a4944
     ]) (by decide +kernel))
     (br 83
      (chk 8 3 2 2 5 14 (p512 [
  0xa48b3e9cc8995e362368d1f68a1a71f0faa123e6515e5216b6321e5ad4d234153b0ba308e2449828b11f8394244a62a97f88d6ac82d2d1f51c5abe47ccc51ebb,
  0xf283ac27d234659a61a51a9916b258788290ed310747da61448987a4b7d2968da2f634eaa482a6a285314063a2344c51f529828b0d2a9328f951c8b45cb19362,
  0x4163e839f48d7c8d12d47fc6e2e2347d1851625669a363bbe467a2d3aa320a6996a08f27b4e0e3e47cc94b51c51234cd745cff9184f4146190e69c6cda047cdd,
  0xa948b3e52330c6c1f505528651c47d5a87f509052853a18f4ae8e8ea6b370f956e1e95d4c9588b27c4f98a75a75d08faf89ba56cf4588b8d9fe8bd2c4dd1f468,
  0x5fca3a475523ca147c68d6c4f937338cb30cfe235167f98456c1345ea69e85a
      ]) (by decide +kernel))
      (br 146
       (chk 8 3 2 2 5 12 (p512 [
  0xc9592b44d8e4157646da627ca9a2ef92c5595a8c328e9d8f4589870518e3fb0ef918e4b8c744cb13faec1eb5d4a1ae730d383a3e970894bb1c7caa41cc5d3aa1,
  0xf86d28ea8c7eb2589310f443e62a1d6d9645c83a2e8f03da59529d2031b6ba94132cd8285fd1e8d947055a887d74cd4e87caba5dad4835292b2c2adc153b4ba6,
  0x112a92660acd1b461a0e6796a45c83a2eb57c82126463a7e8ba1e8358b2c27f3746e0a2a5f2d711b4fe0a5883b99f0565a748
       ]) (by decide +kernel))
       (br 77
        (chk 8 5 3 3 5 14 (p512 [
  0xaa7a9bc7c8fcac66b5e369f18630e6a2360a1a4c3426521074693a71588c1234cb30ccf8e8734ac87a3e8f6895d30c41c9e329c44ea6ec118238a3e67cadf297,
  0x4a82c3e3623647a8aacc163e28447a36a53366a47d6f33652d11616688f1052867f0748c9ba7691bfd760b52c4e24ccdc4494b5326eff3061e2c4a12d4c15789,
  0xc15d8bb35c41d9a5dc7c4f60e6b8f98da3c3e59aaeabc2d906ff5a8cf3fc7fa0f051feb59184c91eb520c5daba67906693061e8b0cf43e6e414298d30f478589,
  0x27f3716a608e7531323367e87abc1de8a3692394aec5a8cd1de7e4a576a31474de3f1b15e2749966a36264
        ]) (by decide +kernel))
        (br 149
         (chk 8 3 2 1 5 13 (p512 [
  0x45196f2d4c3a5a362bd5d236579cd3e34d1b14ac123683a269968889a8cd10a3b0d3b9b9fe73638c319f3747c8127cff1a21f48f61b1d2e34462586713e552a1,
  0xcccd11e66a7d6a514a2abd1b378ff34d52d71ae8f8da8e882962a52b246d3f5a8a52c449ae976ea1f4a514a9f28a9ba5d8223e6b91f0554c6bcdc80c6d134cb4,
  0x8eab30757d4728a9b986970aca868b5a9454dd2f3f2775734c8390584a3ac4b1c4deba849491ff5d1
         ]) (by decide +kernel))
         (br 143
          (chk 7 3 2 2 5 12 (p512 [
  0x32b6b14f8c32ec5aa8c8754a84a1a8a27eb2a3883cfcd34dd1333c329a69794846a1e899b5072262ea0f2915282a654a20b3712e71253135888933ccd2966ad1,
  0x56d952b75d45c94a0a2367d4f92954ad428c9494abb26ea3af31b7c84c5077f91ebb2d71b176d
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 21 (p512 [
  0xe152a36b812e9f31ca923e6f0f20b239d94b2a43fa3c4dd3e68a2ed78d84baec5dc5d0927e84cecac96294932d114b63a042ed8f1b0ea4688d9a8af94aa626a1,
  0x7f4b0e68b93ebb22e45cca8e9a6c706534e969d1a6194d324c970c64fa65772922e4c89fa7ca95dbfe0e22e4b8d33fc9735cdd431019b8e20a65d0e26d5aaed1,
  0xbca02899823060ab095b44e521019bc75134a532a50cf94c8c48ccf52d325859a43d2352cd5a228ea5a2c4a597234ed376bd0c7f87345c7fd2cc13591d27d172,
  0x8e9059d8f99a93533e2643e4626e63c3e8e23c30576a5a8f0715d126ea2d5831d0fa5a87154a27292962d68d8ea8e2ecd3948adc754728e8ea3e1e4a626992de,
  0x6a313eaf8b8d5a8f052de54bfe36d72a252d4783a1229463d7d7b21e8f31a55eb71d22e34e8f5926e639018e85d2656152a5c8eac35165865c747fa95af310c7,
  0x4d1e0e57c5bd5b4c81160c7466a37352a269ca66e12ec746c8d98e7d89b4430da6184cd27ca95a8af1bca599684b4c2a67e4fad6464f6764149ed766e33441e9,
  0x1ccaa7a9d3593f1524fa64d89c427e6f0f1f2cf212c726a94d86aa43c8e9f261cfccf47a5ca3a2e9ea7667a465e44758e82cfd2948c415299f92991d144a6aaa,
  0x614a48ea8eb0c3cc7aa93722e87cfd1347aa4aca269e835bfcc7c3ab6086a3ab6490fa20ca699aaa9443d8623e2e4fd175a81ad5227eba992d5a69d20a7ca3a3,
  0x12320cb526e91a1e0448e27321d7641ad432a3516107798ba644d61e8287d415629f11a1f532b09234dd
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 86
    (chk 9 3 2 2 5 16 (p512 [
  0x3aa427a7c1dcd38d96a479fc3f93e30c241d8ae184715d9a65ca2d4e08b7fa362ed3f15eb965c8c3fd270a6af658bb46cb9478cb53c3c5493e7fa3e47ad62e8d,
  0xa2309ac8725691a7d6a2ec404b1284fe42c0c94a7e1226ad32ec61cd30f6391b3fd430a66b10f39a360e3297fad4a298e4a5a7092d71f458bb1763fc7d2e4d64,
  0x27c4fa64f944e3a4fcbb18427d4e2f370571a48a92eb5aa53240d8749d097c92754e2f4b14227ccd4cc8e52b521e16c4b97413ce62b9ada66788f21d0f5d88f0,
  0xc3ca1a6e95d2d1e43e364e86927c699164f89927d017fcdc15ed335ccf4ca3c50c9f36883a468b27d327ca7444a4634d327cc6e3a1ad092064593e2855532df2,
  0xc4fb4e5255d1518c770da3bc0cb327d3246c31d3ea521eb13e64a2ed5b4de2e4a49f4d4f91fe818d394a361a75584aba991f31791a8433ea695a4e0bacd13f5d,
  0x4a650914e368fa3d1d46b6988b4251b09e588c22ed153fe4e5c99e2ba3095d93a64cf288b33e47a9711d4a5321e8d6d303d69a9e475528e9da6a55e1e69863ca,
  0x2c58eae7f9772733e46970d6224831dcba22c44a7d4a27ca794b4c46d32848461f5fe2ba992896d1e94e575354744e9fe9907fdad325126a3d4b89faca8aa6a9,
  0x2375726aacbfcf929c8b89d23c9e44dfe3
    ]) (by decide +kernel))
    (br 70
     (br 83
      (chk 9 5 3 3 5 16 (p512 [
  0xc9530f4163e8b0d63fd074c57627c2edfed12e4cb2373d2764617668d9d1f5a8adaf33d4d54915b5d9266199632d3b311f265a3e1e0ec2d5537fa26cb2e51717,
  0x4d3d9a9f233c7c99f351f4b1879454ee0a4c57f33d3b1f14a4d8a2ae49b16a52aec3f8d28310f7fa0e9f35881c8cb52f30f2387fa0abb34c54c3cfa252d33e47,
  0x81c14d3076548fb0f479fc1fccf4a4ca8d90708644bfc6f548c31a6679ad1b26d02a3096658cb30c65a7cf9359362a5032071d3e49b9886b51a74899a683881b,
  0xa0a670d682a971b7f88f15327eb71b10a438790f84821a130f3fe2620a8f4a49f1f3093fe0ebb18641c41de4b5124c37f8a90d33586ad1328a140865976b546c,
  0x9428d8588d65091c32cc61e6711e1acce13c471f606225f2236d31ad3eb519622b5f27c6f20abfc1da68d86b24d1b5449aa0a8eb4d0387aa48aa4640d059b835,
  0x26cc31964d
      ]) (by decide +kernel))
      (br 143
       (chk 7 4 2 2 4 11 (p512 [
  0xf1369da52afd149fcd60ad11fe4de5258840d4a9fdb60a4f5356882ed869f3444de7b0326e899fd32a116d8296225c82de48e4a4afa0f0568ae41fe9eaed4317,
  0x13b052c48196b5e50f459053e4cd4fad48d94540e0a22c9f1a66e991139b93744c54b4ca59a96250d294dd3
       ]) (by decide +kernel))
       (br 139
        (chk 8 4 3 2 5 17 (p512 [
  0xad110643afe31c838552758e618c3264d74b13f4260e1ff078991352aee6e27b1327ad191861a0d6319636a110a5866a5f48527a35d9cab96343918639ad42b9,
  0x7a464fcaf15f0f3290f48e2a15f0f47a5cb3a0ea188341c8f4fd659b937143528e2c48659b4974cc761e4f4b2a8b29919434dc5951252cc427eaf9ae2665c8e6,
  0xff37051516ff4fd435d88b818a3a6b672534357857d0c891ad3b23292ad95f30caf49e870f2fe63a6e126ff55d3a3fd5791cc45da060bb8ea6aff30e1e57a3c8,
  0x49d431
        ]) (by decide +kernel))
        (br 80
         (chk 8 3 2 2 5 14 (p512 [
  0x321e69cf61243cbb2c5298a9f41a25d1acda3b89b58cbb46cd328e0611e36cdc47cad0744cfe214819b6121ac7f1054d9a2958bb69c9c9bc3c5d8ba82c1d3e99,
  0xcb3d19e9fdb65631d654148292924d84fe20a91c0c8393e679465d9fd0b0911d9c8034bbbac74ba43c8390715251bfe6e4c50787c7452ca41ac892aa0705618d,
  0x83b1e270f1361373920c4797481a1e23d6b82a166e2142ec760e415372373d4765619f871629ac3cad8a72389b444e89b2ed57274a61365dc9ccf41e0659481a,
  0xafc1cff20e7fca53522628d037fade1a6959ac9b83a8e3fc959a65dc1d1b44ed73712b529124ac9b1fe5340e3a31ca94ec145d89f8a68f9b9368189b83852a2a,
  0x2ec5f
         ]) (by decide +kernel))
         (br 92
          (chk 7 3 2 1 4 13 (p512 [
  0xd388ba24d0ab11fe56e3a23e6a0922ebfc7fa5c8908707828b8ade9aa0a6b51e1ec315f19b435b5754ae0a33ca515ed319b2394893c150743d0a50d2344e6b09,
  0x2a425d077fca4388851748e9c4a994c1482a3a44d2b35869a3729476aabc84bcfcd3a1c8cba87134c3c82a2648cd334cd40e63
          ]) (by decide +kernel))
          (br 62
           (chk 8 4 2 2 5 13 (p512 [
  0xa20a6756271294494dc244f9524752946da2848a96988f0aa0c4ea3bcfd1b15ecb26c0fed12a4ab1d8281560e475124bb4468a12770671cc5125da254a7e1e99,
  0x27ca6c9338845ad41c8e2294b2d12eac43f87f40caa8d88db469627ca9294f9699070895a96252c74f9878972a489294688e2579869b32e0a8f0ba48e525560,
  0x81034a90d47115243cd60db0c4e6528289c9840e7074f946b52e89f28ce2d12361c4e62fa71475057f83520a4952a6c689026680e68b289
           ]) (by decide +kernel))
           (chk 9 5 3 3 6 19 (p512 [
  0xae368f68907224344d6238cf24e33916d11a28939823a62d12d5fe8dc8c35a0647881c75fe2255b83c144f8ff1ac8f688e22b6d158d153493723e070f1953699,
  0x654189b9cd13430e63288b46c8e118699170744d1b358672b68d9ad43879dc3fd1b9a8cb50c7fcad078ecc49f836aee3a9a8068a63fc1e0a34c54a873f41e1e4,
  0x87be503206c30d681a74438d6b5448349ac478d654a743b91e87ac4ca0ff9199e8320a9aa243fe3a87ab63fd2943e261a6839586d0e643a46832260e6b0da11c,
  0xca50a6266a1b4851dc9f0a39fa62d1105b6aec498528d76f404d191a26cf1652064f4ae470713e2d471274a6274b534c3d370906d4e87faec8345887b35f24f8,
  0xeff5a89f22c4a53511e35a031d7fc149b8bb47a8e51e3640c3d8630c43cff4158632a2c77204f94ea6cb688f25e52126ce9467158894a0a5d5296d2da48e0e67,
  0xb28342a966ad1272428d28789728eb62260624667a36715d56234468a7caf46c5788e3591b879cc2a9a28d9072be0a1a25327d0387a3c2c4a310b672c8d140d1,
  0x1c972243505f8391eb54f86b1a482a0e19e23cdd3f29727aa8b198a0d460b54c46d818c2416c25d03a854e46999621543419233bca54a4740d214355849cb1a0,
  0x4241d23949235b483c150a1a9034ac23e7e33aec8b2c2a9176b14b8a923d31224971124b92c25d1b5897c8288b2d5235892e449cc5a9a45895222c75262528ec,
  0x2043e50254a3c8e90106a24458b122c6b4e9c4b391e829058384fa3c9741c9a8ba82a244b93e7187b0c2cb5b48c
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 78
      (br 77
       (chk 8 3 2 2 5 14 (p512 [
  0xd928c14e43fd2e39a2c7c8da43c0d6a424b53fd260f93ea3eb558d4f0f12e594589f2a12067ca5e1222c1aa7a6d43c45b2d6a40caf9fe35efe65ad5315395f23,
  0xe47c916733789fa3e8b49c529b56a15c6b24a6082b8db7fa3c9c81bfcbf96b1f116cf4b9253355f050de5eccb0979eaa6a3d949ecc58609e59a5caba86121956,
  0x204b112b1b48161a12f911f458a3be4da294368a17cd95861b596272f932e3ab52ca22612398b933e4a24e894
       ]) (by decide +kernel))
       (br 83
        (chk 8 7 4 4 5 14 (p512 [
  0x73fc459f2b529665c9e3a2d493b4cb932d3f2309f9b8815a8b1b4c5ab2c8296b4b35825b4ca123f059d856da77d58c61ace3613d391cccf10e2593d4fb4d170f,
  0x3d3949d2b7c8811a4a520af9948d33e5294153e1a64fcdd3b10341d174b1ff1b196a5c9d178ead444916256b79ad1b22df233cd23e4529f35d4f56a33c829430,
  0xf9699ac40d464047ca855526eaac0da626f031874b1a7270c3509a75d0a39bc760b2b20a98a4e83b2c9b8a18f9fe8bc6c47a3e19ea5df51f414a28b08b828d33,
  0xb3059c15464c4
        ]) (by decide +kernel))
        (chk 9 5 3 3 4 17 (p512 [
  0x6206a1a4ac31824491f3748c27e9794aa69384bcfc8f9b95b878b191b2c36a862e194174da4091741d53ad9acaca732b2268fc6df241491b4c389a68f3053eb5,
  0x5c933e8cf41d4220acb46d1216c8f11247b0c4b90e47b2c82a84933694333c8f0e29485d8ea0a5921e670a333e0a0fb8720f099487d0de9ba24388228f8eb5d1,
  0x6593d21eb945d75a605282962b92ccb591d2cc7d26a49d0f4fa3a67dad969921e5984150359c9c9e9590367c252e3e62e2ccb29f32b1af1747543232aa4b8872,
  0x11e35a3f35053296986507d3298635d2c58adb3b0ca35cc79ba1f1b2ca2c4c3aeb328d831e0e67a3d3f9bcac358ba8db4e4aa1256839326b89f2562071d1449f,
  0xd460467f9ac2dcec6b91f1b1fe4792f2b9b85b2af3b11f1b87858ae44157f95a3630cda83cdc5998e49c3e120c149986368d74b46c619670f8b90346d0f2b71d,
  0x3c749b8c327d9683ae51f20e8f91d162b956eaa31883b1e26b302e26a8ecfd31659055b5727fa3e1e1868b2fb250af49c9f4c9052946992b2da69708f21d7231,
  0x2e4ad3276126b323d8317265995579398932c931622eb1c65b3e567f9251f52716647a648b196871866d838adcacbfae4af8f838a64651864fc14a513261a2e6,
  0x6094a5566e7dae88f994839bc41d5b82a3ec35c90f4c48e93e1ad05b188b4988ec1d31aea65960e23e4cb7d24f0520682905529f42fb5982ae427e0a528d2c8b,
  0xee67a2c49ccf4aca24c9024ae020ee4fcac652facc8495f61916b910e4585f5c50959a8c28a7a20a6f14579448135954b4dcfa22d2b30c3d05f23e0e
        ]) (by decide +kernel))
       )
      )
      (br 142
       (br 75
        (chk 8 5 3 2 4 21 (p512 [
  0x13ea3c61955304c3638a9284fa172c32652718e549f60a91acc618cf44d4a17667c4c3599ef99b8a51d47d20e9b8cf95a2c8140dfe22cf91fe33d1657c16529b,
  0xda7290c3418da2e90e8b91626ac31431748d0ab9094be4d15a8d130cbb33c862944dd9e34976cb2e5163fc5c9ff0f19932e527fc16a22ed5e1accb698bb2f6d,
  0x2e2958ecb0993e8ff5a8cf4f4c7658608874b16a639f2bb18f3b13f9bcad4313083decfa4e56a49d372d7056593f05d7fcdc9ca8650e6f0726f1317683c5d422,
  0x7d0522186d1f66e63a0c7f9a617492408c7214819584c86b4fa2e54bfcc73e47f9745489ecfe6eb50a8cfc6f9e880aee4ea5086852060ea10e2b38e6ada7a4f6,
  0x12b1c55b1826997ef663a6e
        ]) (by decide +kernel))
        (br 90
         (chk 9 5 2 2 6 20 (p512 [
  0x357a3c60a724f53f2bd0f4fa064fd2b29d160bb45c4c39a4ef91f29f9b90744c4c94a39c14af9493f11653c3c87cdcf92b687a6f238d843d0524cda992951e9b,
  0xc819a2579405030f92e8da7f1021b5a6176d3818bb8b8bb34d3ea119e2f69d94a192e8d3a48bed74c86bcf4bb54cd12248bb2af92565bd779ea963632ca15bc9,
  0xca4f4614fd02204cf41589388cb13ebb35d0342852962851c46b9769f1179e8bb9ba76a7458d12a49f29441ea67f94b9bb4c698aa89a0b632caa5a7a2599e8b9,
  0xa1857dac38b5cd1aa8a1d2d1b20b070d7a5a0e9d9773726e106b5b0cd12fa2a3fccf49cac7f8679bc4d4245cd73448a9f2a926e83cad4f2914a3f89f294fa3e4,
  0xe51abf371f317539051958295281b5e571b11b5193928ca94590545d3e0e2834c88b236626966266e7db387135c8132c22d0689996619af3729233da9caa7b4b,
  0x720a91a2687cde7641c35e6e7fa8d0326e7faa2a5c9e56a71426550113d80a933f15b7fc5c28f0e8bcddae59c499067f8bea1898b5d6cd710f89a926bce53b21,
  0x768bb5d3f372aa56c609aca108b83a02d32d6a320e9194a89942b3aee6e177378b859cd745a7260bfc41d16608c122cd7c49a737a595134c34e6ebb26f4b9392,
  0x359965d9f4891ae99286b11aea3459657c96750c9cb4421b5d52204196cab7d2d134ac564ba9cb4440aa5421474b32c65a2c65aee2e1fe8325683976a10ff95a,
  0x5e49f83a262af1359d6bac95b0a1a5c4ea2196812ec38b449f09348d961c5a28b9e93f2b6b3cf4b39a250c4e7252c6770e91a0ab5cfe56ff1122247d51962174,
  0x578a1afc1d272268ba4e284d79f87f57d2c69c3c61cc3
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 18 (p512 [
  0x143fa961f1b11b23e1e83857e7aa5982ff91a4e40507574114a4a93466ebb53853d6c638c73fd0635d4652cd144d5f50cfa46cc720d4a1831329c8f5dcde2ea1,
  0x865d89faeca39b9a7292264dc9bb45ae44c491fcb387c6d32344a916b8794634e4628c9bc9cd3a58c149ccf9d9ac839fe5290a8193734d5193cac82a6eab9372,
  0x4e4c1368ac9630f48e26a568889d5d6f43cd32946985af908593a1e69a7c5d90a6515b4f4aa3686d5292b8182d1b493b3e854fbfc69a6e528fe42a0457a3c3f9,
  0x2bf2b3fc7f93ed3011639ae4f8ffa5a628508f63a36a51fe8d952aeaee6e2df43177132de3ea7b3787889044d65299c93748c2d609d4b1139304fe0d63f8f4e6,
  0xac305daea2a3694932cb982a2c1acbb3e8d12e92923e0a990aad64ca43e0a1393093240995053e8bb93a9d4ad30a39595e5da369ca7641e861fe6b0d6a52eda6,
  0x7936c30ba4588a369521946d528faa71752154a49c8da6ea330ccb3ea660a8300f1fcda5186bc6cff6088d90f9bd55521cc3f82e9835b1fe0a873129ca3c23e0,
  0x654a294854c722182a70d66d36232a9442861a15622154a345824dd4e7d19632cca60a66aa1b4c11742e8c12a4da4485d3e8e2d111b43d4a4395e1f4854f8a54,
  0xa342ae41744db054ad117260860aa25d52a2c8daa2608ba0ef1b544813054a21572a71965d8659a2aea94c12e8409f429214429948936a642e865accfa17454a,
  0x1129f23c60a6ca30
         ]) (by decide +kernel))
        )
       )
       (br 54
        (chk 9 4 2 2 5 17 (p512 [
  0xda5634d09358a9899092be0a8f2a69b86b3e535618a569a040674dd868525cd30c16193f3552ae6ba3e4344c33e652409ac1a64da96f9213052b3139bd74faa1,
  0xaa1a2a55acf6527d0d640a4623d377c91748e52206599a6c31029f22e34e6e40be48b9a72913e68c8d4a2369f54d4b1ad135a84914ad320b2b1534294a651152,
  0x40c145fd273066ef908fa86a523d657cd4d6a2a49911427d023e5520e4973fd3305668991a6c1060a95a6264c10c152b4e8e20ed391d567a26412f054cd94346,
  0x1a24e42ea86aacdc8f7cd4eba0caa52641953234a6cd19ead44f8c226f05132657cacaac8cb49cbb21e47a2aaca0ad30ca82abd5259559688f9608578b254ac2,
  0x66eb09062ecff23e0a2242ca7ca96b87126482a2536688d734423ef941516555264fa9c409c432a6c5942c9ae9f82bfc24e8bd849b165f22bd8634c8b26d3e8f,
  0x755186688af4b8b323cd1378d10feada5d321a2a5264972a4609524b99e66aca65106538a54d93e810a9419a6b2bfc3887727c93be54a594f954a3ebb0509726,
  0x25c35d311a687a635d5299af918215242cd47ccf54a3a99a4d424982a5408529524ca13351f3590a5459665c8a5688992e613234b93526460932a1cf5a
        ]) (by decide +kernel))
        (br 90
         (chk 9 5 2 2 5 16 (p512 [
  0x8ce499668b7a0717424b2b345da0789207270d1bbab63fe7f4b102d309b29d16508a4ac5a211668965294fab13362f2314a25d072e99a334d73464669a7e7b29,
  0xd0a52e99a26e689f44d87153dc5554590720f0f5553e58c625fe66a7c43cfabda2c539171b91cf42ca7ca2a5b4f9455025d2aa417128510742a6c35c7d409366,
  0x33d06b10ba20c8f429521072323dae9f20ec38285492e8bd148f43c819024b91641ea7377c87c9328f107a28adc0c9728e6e35e4623e1e7310f7c8a391c6d36c,
  0x22c9f6b94222c9f4d90527e56af1026b93e688389a24ba0c8a3445a25c510e292893289f42a91699b2844b44a9152990933e90733d1e28ccb458388fad135c5f,
  0xc4b26df23fe0a564a726cd151a2c204659b9fe27cbe14a40c152e22c9b32df221f3749e2e671a69d93783ab634d277cd443f8ff47c81a6cd7459a23e502c114a,
  0x4942ed3e83987052c29ca4a93be4b89235656254
         ]) (by decide +kernel))
         (chk 9 5 3 3 6 19 (p512 [
  0x8d3240840c3d237c858a94f91a32394a1446e6e59a462b6c70c76094756d17afa4f3748df24254b1a3274fc46da2579af239492b0af83a0687d4d23699f67aa1,
  0xe5052c4ca27c304afa5be483967051768495eb116689a0b3b0b19b9a72b638c327c9ba46b10d64dbe5054084523c4d6ba80a641ea2487a47150a210f4f967714,
  0x2a48566ca427cc3132529866f28e0a3489913f4cc159a9eb443390f41487a0a675490f60acc1f3373fc94cf54a9b3ea5c608f92a54e958689f235a95a62964db,
  0x5523fc8f4c8828cb613fd5f0f09f4080ecfc2e50a2ec245320e7f8ba8b5883ab45521f2be9962e22c89102cb4cc8d9a1ac611052b8fe35aa52709982b3452cf4,
  0xc7cb04408cb19629ccba3a466552cf4fad31663e4b1132a5328b1204f9186458e254a727509f58a144f974418ea2ea648491e31d661d53622e84ac5355c8ff2e,
  0xe42b9a5118d7345fe95c8c8da12a5a1e894cb360a830ca5f532265250f454895b4586196a52653f050c235a0a52c6b0d6cb52be4415f220a8b0feaccdc8152a9,
  0xc31948158851c1c3e4cf58c244acff4ed628b152c3388ba1728b9c8811f432ac64a03fa1eb331cf94991e1853eb14289ca7c61a4a40aa4f94493f27e8d8cb95b,
  0x85194608ada975348df268965099b2be59a15f5348eba7daa8cd2a429c4599a65549827d0c132a9722594612a451d44345463099c5994a4cc241fd964dabc22c,
  0x1622c91254a7cb324c58a6d9a0e22eb714f50946d0a92ac4c11626090aacae2993e8a51165788bbe5259e9f4cd328f91fe7c936992e44c97226559589d43e66a,
  0x352cc4cc2452abc145524948917492aa53e7c865be4658ee47a7c7c8be3aa0e9b1362047327a253232c892cd86cd14a4251b
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_3 : ClosedState 218 (0x6001000080008800000000000000000, 0x2000000000000000001000001ffe000000020000000000000000000) :=
  (br 53
   (chk 8 3 2 2 5 14 (p512 [
  0x7ae63ed110621296c9c8d7c95231c632a4bb508c75c89390b89aa5091f2549b596212a0ad4a1c3c18f2bafa7e83ac68fcb5a22a53a29461226b7b2c87ae51717,
  0xc90734c419965592b5a8a5284bb69a0f2784880a34b5063a360b2d3f63a4aca57f85319641dc48ea5b3f18c1b686838a68b87869cfc8b1c4548c27ec04559fa8,
  0x2a4d28cc3d16cb0c2398ea2994a378a50f4318a27f14df254a84378597ea2a0834320d018489d22a8b20e1e2848d3686929452a0a508db2523552b91a62c65a9,
  0x419130914c6f34c5894a30a2c3360298aa44246f638992d50655916f92124e9522a4f918e54c4c468a33d9f8610e244aa43a8a26d278
   ]) (by decide +kernel))
   (br 139
    (chk 7 4 2 2 5 14 (p512 [
  0x628626059dce12218ad2ce9687b35567f25a455410ad2cd1396c2e7e22e071f14314ccb1b5a2568f9638cb4584314c8b588c73e49f8b1459f2ad10a36a8626bb,
  0xb68a0ea8d5585b32c8b30cd34708113d8654966296b195f4742cb630c85ab48cae47145ac4b1afe1ccb32fe8b2185c942579977b58e171316621285a0cb66689,
  0x32566618b330f0e455074dcfd26e958b383c
    ]) (by decide +kernel))
    (br 89
     (chk 8 3 2 2 5 17 (p512 [
  0x7232431567f89c3c4e86d66a3a19a5c9923350236cfcf940c1168794d9a9e9737b2e9452e50f163809565cc151221ec93f6720a0a8f4545cfcf949c45aae271f,
  0xf52724e9fac6170715683895c9c8b2ac45c1e8e2acfe1fc60e5b0749e171307c993712ac7cc1496a4a4ee86b1a39092745493b052c4fe0b1b7a7f4385841c952,
  0x2c009921326693b653e455a260a5892b5be164252525664a12b18a831edf058e90910959d8f052accb8cc9c64a0aa39159d8f909d93a3b052d851515a3cb5161,
  0xc31967f20a95996a1c
     ]) (by decide +kernel))
     (chk 9 5 3 3 5 17 (p512 [
  0x965aad5d8c66590b3992d1cc3eced0615abb32c65986509066d18df225aad28463b2d524092b558456330f4fc58aed0b107a3a16a911556a1ef91525cc7d1713,
  0xb44693258d2b238cc2ee7e4588b2ad2b96b34495162f88b4ae5ab1688d113a5291b0343ca091acd17411d1643da2b15cc7c1430b9fa1e2123ea4a8786f10d094,
  0x92942bb10331e968383896a773d2e4495a2559734341c7e91521572568b92a632b145c3c4050f455f2116f958895976f91764ae4e878c32ee07052a5421f4459,
  0xaee3a274af152138fe5593f4dcc76895b2d1f22b4b9a1c549f8a93f957256693b2ed250e292b443e506ad10b41ae410d8e819863457630c838588339cdd6215a,
  0x95cb0c41a06812a616474fd21683a3aad13a42ae47f8ff56c642067556c5516b113a10737638c62d3031773f2ae4a2842859d9bb1c63969375bc509967f0c79b,
  0x15d8c61a20fcb467c24a91ff032bc8ea1234509639533b1092bcc64551918f092be5608184a7f3b818d12a5fe5b4193b16c63964a3b0c632a4e60ea34ab42c85,
  0x962d976852e85d2042ea94858e90b4ea84349862b4f911ad11a2a3aac3498f2584863ab431e56558c765c9d072e62a7fb34969425c8464c234ab44264a2363ad,
  0x679b495aca46ac62354b27246120fe21a9475018cfcd33ea643889e8d8eb44859011c53a1a26f1c50a156711cc409744f46ae42d97616cbb2091920663a0cbb0,
  0x2a49d63cdc5a93a2758e4c8b526553270da3f8
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_4 : ClosedState 218 (0x6001000080008000000000000000000, 0x2000000000000000001000001ffe000000020800000000000000000) :=
  (br 89
   (br 143
    (chk 8 3 2 2 5 14 (p512 [
  0x15ca7464a166189d2c4a32b917464c37e8859173f44e5a0c94167e7cd05132e4d193ca46093a568cd10f2556e1e40d0119a7ec9482a649cb464e3e51d22e26ab,
  0xe40b041033587a2c9ca461f42ae45dd0158d399692587aae4052542cfd939171f48b24a49efe98a2f4121e23b0830e5641535b4a7b2d18292c9d03a2828c14b,
  0x2bcfc9f8af2b56c50525938c217d0a1414ca4b2715c2c1befe9ea068b20a1bcba3692b4ec829
    ]) (by decide +kernel))
    (br 78
     (chk 8 3 2 2 4 14 (p512 [
  0x149fa17133ec9c3064e9f9696f49d0391c1c8ea6244e6a32e06474b15c9f226a81d54fd0ff132268b227250fe898abad91617bf80fa93638ff3f2f6f940e0f0f,
  0x19b79732b24a4ae5b0b4fc9c66a2644c91abe5f3f85f48d1940d3e2049f48e7f170c7334b9929321b485abe6f06a7f125a09627ca528bcf489a4a4a59a24a65c,
  0x252fcb419b23b387d424991134ca4a84cb465c8cbe32c5585c92a161b51d9fabe5f3f94b42d5f05cb1e0a56cac9fc4cde33484a3b3540c4166a818b73b12d475,
  0x12910341425
     ]) (by decide +kernel))
     (chk 9 5 3 3 5 18 (p512 [
  0x68fd48d4631c6549e0b3f94905264a116c669469199615d0b28e7e6f4085f5fc84c1c4c942814f89fc1d7f0d643b044495abf8ad3e62a32a2c5691248c261e7d,
  0x927298a12af91642d0945d1319649cfef90a91a67eafc765a57e3209c9ac7518cb50925aa92141fe7e918292745c519223124e8bc24a5857918a9152cd3f53d9,
  0x9dd8d4b8486222e6397d6740c63a0e32e2f4121250cc741d0b0515248a2e50ccb56cb4197432b54993c8e7e1099394483c142ea2f2d20a8c8b250a1466ab53f2,
  0x11d2755a1424a610de439fa1214c2c52552d1744d079386a7f1f265a3a6f9692757e320d430a12b10d71321e1e43d164b43792d8b9fc8985f0f55ab4568cb4ec,
  0xfb2c5b408608cf053f4ba6f5c90f42c7f25685913173442686b2e9126f6390713c20626829620ca8123a0e44d055fd07324b111d8f0f45884b049919a89c5d67,
  0xc95681328c345c674fd093ac3c3390f548515c9b464a462d84352465d44c1938593360e2c51d4143f41c84a06688c1426fe22ec119c9aa4b092398b83c3c19a2,
  0x4a89b1e5a5ca130706340912414ca10c589033f27da23e45d1d4de84c9c5c848a46329725f9f92327e43424fe0b92ea053f1716211cce1be7e20ac719cab2c45,
  0x969225f1bc505094c593152572501fe
     ]) (by decide +kernel))
    )
   )
   (br 65
    (br 69
     (chk 7 5 3 3 4 15 (p512 [
  0xe1b57285c1c358da66a0b1f2528398e4551f7f97225ac71931f43c8392b41e7e8fbfd62ad03698f4328e7d8788523ecd1b572578af4fc579fecd2e4c743d5b13,
  0x9f26e294a940e1e95c151731ccd23a0e7051ad9e40dfe25a92cde1ed10da4146d66905246b142ae458929578d64f9f
     ]) (by decide +kernel))
     (br 139
      (chk 7 4 3 2 4 12 (p512 [
  0xa34465cfca5a7b095c9ac4a4b93f54256a5635a7b1f27e7f8ff42c8c81e31cfe6b5086b42d274257218e5c9ad0b56c4c429926092b56d3727f13688a147d72a3,
  0xa59fe57cac3254256c2c9b98e9398616c4b879292e55e7fa1c658b12570910d8e12b56b1dfe1fe6397c96c1da2344c
      ]) (by decide +kernel))
      (br 143
       (chk 6 3 1 1 3 10 0x1926990334ce70b12c6b27695a06ff0da34d3e2d55230df32913e439624d5037f883b34b19493f89ab45489f61a06b9 (by decide +kernel))
       (chk 9 5 2 2 5 18 (p512 [
  0x634992b1d6231c64865d0491638b181cdc43e07074390327c2587da5b1c9196a52c4364ca99695f297c839a767d13f43e123e9ac948af6498ea90e663be626ad,
  0x92699ccff18ecb0925496a5292b3fce6d10c241da26535868a94cd5c9b4506128396542d5227c73425321524fcc49194927206a4922838a3a87414a55995883a,
  0x3e7d0e6328a927d9a438cd2458e0cc873344088767a624720a414875a92210ea5549f5a22531d4650923b3b0ba3996c40c2d4218e54819a85436892e261f27d1,
  0x98ed1102204a9958cf17c7f63a85f231ca927e3fb4468a1e6599e7fa1c0ce5b32da2638a0c246750a1619cd354c160610220499828ba52b2c424cd399966b28d,
  0xe509fa2289fcb6761fe63914d7130a534c244dc8eb1e7f0f6885b1426b19623a8398ed1969427f0cd95abc31e7e3395f0f5492b0cd95a1e8131c4de964dd2995,
  0x79a2c1638630b665b1c335a263ca5f22846899707196c73fd3e8505f23a6b20a5b19269dc48a40996202638d72b13f31e0a4a4ff4de7b271fefd1378ea0f2318,
  0x757209ad11a23f99e52d0565a272727292996968cb268cb2e973079480874b4f67e33b4441d0f689acc37fa947f8474ac6317309668ff4c45898c597e868a8c8,
  0x8acad034fc2867f070a168a065493f27948cf04b2867e33b45feb525619e590ca40934b625689a0491125422e83f33d2b27d96102a17e880902d1284c3142fd1,
  0x3289921e84b44eb4313212d51425a22e97241cca6b25248da23e4b1328bb3121e6099e194335025096da221d2b40d436590325aa91124f88eaa89f35b468a3e4,
  0x9916487a12d110f689944889f5c8b11627ca166598659
       ]) (by decide +kernel))
      )
     )
    )
    (br 143
     (chk 8 3 2 2 5 15 (p512 [
  0x4613f64e87b443449f87a5669a2a8b21628eb6a29572508551c5d726b13a2b4d18b8c64b53f0bb8ba7e21572a31527eaac68a8a27654ae49d179767fa2cd713,
  0xfebb34d4253146558ff2ae2acff1f6032b494adcfda24047d4fd250fa69a84ad548a3224a12b53e3fd25152468c2ad4588b4fc7f992a10734a65ad18b88e9054,
  0x12d3b2ecff1768925a95a4e929177fa8469ab469a7434d0595a16b90e6414cd949fe1ccff4496240c81a74ff1
     ]) (by decide +kernel))
     (br 53
      (chk 9 4 2 1 6 16 (p512 [
  0x45129f9385f1cc878b8cb24a8528c7322443aa4528692950ad1167379ff1713f49cff688de4fcff8ba34558ab4251a399b4639fe8bace23846e5d3717a2e26b9,
  0x1e8e89357d0f9b93a94be4414852967e8790f7f8ff94b44639a226e7d57cff518ff49c5c39926a989a849f89d42423cfc23a7c9ea2e1e4fd9e1a254cfd0f1093,
  0xf45285293e7c86f518a3829f4ad182856384fa2e7d264a9345fe18c294fe37c04ca31cc934c7cc248ad6c8aa7325948c70a6d34e9090875d4d442a8c7324c64a,
  0x95b07276cb1f2cf45846cb48b91a30994731328b8969d19c688d141cc265a2c6590ed30de3fa8d5225a2b61245b1c93a7449c5f639274e87322d096895b074f9,
  0x2a52759622e8792d43c8aa521e83a5652bfc22e33a64a5229cc0c4712646727ca5a22b4a50c765be4898a57f98ed10c765976264a568c5cda2353f3fc5ab4430,
  0xb4931d4e643a255227a56b2c8b98e31da256a253e3347313a639c41bd25638934eab444b461e1bc4f0d2688e68927cff10e398c2ad45c1c42626474f9234d30c,
  0x71368c6f913f57c7365aa55a1a2c70e23094a39937569a30f0a956bfd17130736898e1fe84b44c7275122ecc934c968bb9391af93fd5a1fc4999a43ab4d11462,
  0xbe3448b3993f33d0e7127aa5a86b3b163984e97d0f1718e6789d9f863cfe2e31d010e6a921e49d0f558cf43ce643dfed14491932c732acff26f0f21e6786493a,
  0x45944f940463a1c4696a4e846b1c4c66a9d6687f3992733d0e13e6389f31cabb3a87272fa245598e4e8b3c9d2d18f156684267aa5a0aa1c9c
      ]) (by decide +kernel))
      (br 80
       (chk 7 3 2 2 4 15 (p512 [
  0xf34d034083eaed270fa399022f9724109f114813e94a5d1260fac745d7624cb585c4c2963a2eac48188142ca93e8e66994a870fa2d9028583eb1d2669a74a707,
  0x7204639fe0fac75db4449a1717176388431715daa260cfc5d8b28bbfc06d767f6392718e7d4b5a217496c147116cda1b4a8a2e8acfcaf8591d0443aac53e4547,
  0x18c318fdba85318cda8e82ed873f4d5fec
       ]) (by decide +kernel))
       (br 86
        (chk 7 3 1 1 4 11 (p512 [
  0x2838ab07387b1c6689d49aa43fd8e3197c388c2548a931ece532c8c72745498e7323287aec4ea4cfa21e838c2426ce21e533e90fa1b2d171308cb1d764f8a6b1,
  0xc70359a91645ce65592d4542be2e4b7c855cc496a4652cb1f22ac0b73f96a32c70b9579f263a2c67c0d968705f8495
        ]) (by decide +kernel))
        (br 62
         (chk 9 5 2 2 4 18 (p512 [
  0xb4ac6388e9525287e5a2961268c8533b2c9f98e31d762597c2fbfc23b0f9b98e7fa2e264fd071079fc9d131f21469f45d3f83a272d20e8985f32d4a48c2652d1,
  0x4d3b1701b19e1e7ea0284896c3c9bc8d278291d45c529328131d0e49c45c3d235141cc1f96a1245b3423b3f43c819ba1c5d8de3f8bb638e6a30d38299aff838b,
  0xb1bd2738c0c30a024b4a519f032650242d8e0ff3f17d67c0d3a87013298b63355e4fa1e43c5296a81995764f45dca48d0d8b522d0f27d2606d0b10e8995e879,
  0x579763e61e6798e8b20e31c932761e19976458a92649d1f3299684593a3791246932236164a4fe532ec9382a7c3085d17d020be81a893726e8919f259391d21f,
  0x93249e5213aa38ae9494c73899275460a14d8ea92a2a08e620aa56387120a52b1d3a6d19a0b639c9c6f95866cfc731524ec3d8e4990733c6798e30c250f7ca04,
  0x1fa61334712248d24439
         ]) (by decide +kernel))
         (chk 9 4 2 1 5 17 (p512 [
  0x14be4148b93e8a9868d2148e10a0aa93051a41e84a42a048290a4ec74b27165882b2c5b48c34e5252c250309d49849a8e594591215c93258c312cbe85d0e0eb9,
  0x8a24174ab1268a916398ba93d0c63d54918de87b3411d9e3795e8712324a91d0e1e2cf252be4f0522e1bc85918934389f8297c3990222c2e8908d8299a3366e4,
  0x4dcc76690513e26334398bf0511a28aa466a44b243b2c4720a439232f88d31c5191d54983552c8c70664b0da8b21e8707039c3d0966866aa33731ca33fe0f316,
  0x5145a9ccc38293522c9f31d9a23457a871731c46aa4328cf1fce641cbf0508d7ca6acd19a912c88b98e8d17475264469324ecb5239880dcc34e992594393f186,
  0x15e2ca0a42484a5b051a92d4548795f4359d1a2d48ba1e2646b439e9092d51750c9993b347c875548f9234da2bd173109157866902474c90350d175aa1c63952,
  0x164bb2ac8b27e4588e639f25d13a5a9922148e410cf20668d0d6a3a8d13250a42d3b05
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_5 : ClosedState 218 (0x6001000080200400000000000000000, 0x2000000000000000001000001ffe000000008000000000000000000) :=
  (br 139
   (chk 9 5 3 3 6 16 (p512 [
  0xa1214289295fb4b14262a14509fe8faa49fc9d07132b68f90224e25b44a944c5da36437c87c9a27f102ff448d1109b99274b40e0e3141a9fcff4582b12cbea7,
  0xa0c638a1408a15493f49df2314a10fe9fc260e584893154a04747e8a6b42c650f962884a269e8faac2247a3090a39a84509193e81f91cab44b1cbe31c5098a3,
  0xe2441fd561090a5ab44815286516496a6e5a9fd3f27cc90d6c718ea91a281448d148c5498ef918f1525635a17070d62ac731fd3f0fda224952890fa6b9a2815,
  0xa13233e8d14dcc518ac917684a07234481e8b28197c40c732fb44a94048150c1c6893e10c9f9185793ec531cd10ab6898e5f7c86bbe45f31d2b8a881246d131e,
  0xc13323204b535896890be449428ca4cfa1f4408e24f9fe55a245f22e2a0d63f9027ea24969a2346468c9f54ad71232f8b5359924ad4b20640b44c52b65797681,
  0x449572d0d12a63a4ca8427ce23f87f50855a4c689ac3fa84be4050913a8ca7cb8aa5031564f952f9156814491f0d69587f2fc8
   ]) (by decide +kernel))
   (br 83
    (chk 8 3 2 2 4 13 (p512 [
  0x711393a2acf115959361a4915e42bb46371f1127f7ca0491a3e19d1f818cf0cf81a72b19378dc7df21f2959a71f53ca910e2a1fcff0fa2b9068f8d6cf10e0e8b,
  0x1523819943f91f218831f27f449fe3e50335c93ca4ff8a82bca4890d6ff83aa435855589423fd1f24e060fa549a2618ec9b4483fd13038a833cd72b26e0e1a32,
  0x17d0306b8f8ec4f09395ca418a2f95976b384f4ad679485f0ff2747e362372b2970744d624
    ]) (by decide +kernel))
    (br 137
     (chk 8 3 2 2 5 15 (p512 [
  0x59379f8ed678fb44123339f4c58de83358731568ca0cc35090911f91942d130d368123e3149b83841a3ec52188f90ad131d4a8b07ea250748cd610c3ea0d42a9,
  0xe8ab59ce22b63d1647f0feab50850b1c5095691c9cd633cc724ec50736798e7d26e968faa141867c9d3f4d84b3150b2844fe5a3792b919ac9398e50a0e0e26e5,
  0x2830b0c283a7e7f9acada0c37a127c8cf454f9d889ab0d09969261ac833e4faa118a2d5233
     ]) (by decide +kernel))
     (br 77
      (chk 7 3 2 2 5 12 (p512 [
  0xf99e3b8f9cc4e96a52a128a95e8d9071bc8fa96060d48546da27fa2c44a025290540491a9489688354b4a120c2490b411c5f2515190d27c9f5031a3012be1281,
  0x4066f3f26f1f35c678bf29105678afd6d370372
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 18 (p512 [
  0x6a124ac839b98ed12464e9a29f0433590120dae8127224aa51225b150f41ebe4590bf03083638c73e93749b441493761a9ea90228590120c7f35e5681a054307,
  0x73204c7938a59cc65205ae22d8a2052931cc584a6e6b3e87f1fe8b08b3e59e7f952810be9f26e638aa9af0593a064a4bca6327858d38492b40c8b91b45062cea,
  0x50c5502830d1498964590b2169f31cbe4a439909959f29f2128b31d153592b1268119447c93959cc4dc39b1c638e72740d096892b4f97c268e248d29a4a02202,
  0xb5c9b8de8489ec9d3f689530347d422328fb3ca9224f919e44c2448c82ca491ac59e4494ad101e9f46f40d9e21912464d740e12a10b529489819f2848679f509,
  0x617d3127e6e4ad9ed135c23a85a626b9fccf6893f03206c719e6b93e63c25124c5152a4f933c4923663cfc54bfc84a0a31ccf19e89689521572731ca97ccdc67,
  0x9818cf5fc6b92b67cdc918cf35caf3f1292adae2ad5e8b2a5f21aef917c3454a6b9092bcbe730ae2194aff4f85897c2199e84835956f962cdd156391b0fd8da1,
  0x2b4f8516565f404ca548a4c0d15404714250222ad345be4fad7082994732724ace655a9433d315164e5f6893149c2c97c679aea511f1325abfdae3450952a2ca,
  0x69912a920a81a462731d8d81744f8297e52d114a2a45a9f19e959122361bc8d3e549cc3385896a9385e4548f03a495e0cfbdd25011354a44a04bda0684942919,
  0x9ba127f21656a126e89202ab1129f2a5f206b2f91249b1484a364245f7c82f93c9f44b44cf284e21f2344e26b19e3891280986a1408829c4a5458a511c30a02,
  0x4150b40438a467e8572652380a2430d5268a8410aa12acbe52827aac194d71b4488d8fea10be8fa24cf3988f91d3f442895483a94a202ff275126b4f923
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_6 : ClosedState 218 (0x6001000080000400000000000000000, 0x2000000000000000001000001ffe000000208000000000000000000) :=
  (br 88
   (br 64
    (chk 9 5 3 3 5 18 (p512 [
  0x6b2c7d195531905d4192630d4e2bd1329c1155e8324c7f50820d225d18685328a714253a4ce243ca0a3b03247175c881a44af4d8a71742aae45c90a539c51715,
  0xd9093f5172a4a68785286a7d0e633a0c39a6c20df28ea0e71818fe8b14a658cb2747319639906a524c9b818ff14f1fe9a2be521fa962e2e4a70cb81b3c9b4589,
  0xd1285f21f4a12e60e142539245796a53974539729118e68bf5064a4b50d687c1d8612447c0cd13f5360e62d90a9330c9d33ca70e69b38c245399e2154b849fa8,
  0x9dca28f95165a8ec5e4e284a70ce57a941dcbe57c8e3619f23295fa2a4a0b1c584fd52c5e1e344a70d152a471b16aa09523fd3ba5cfc5299e06831867c9a29b0,
  0xd874121e24c6ba8893cb50f40c860fe29cb4be4dc2d8e70f2d40d78596d1e53b2d4a2bca929d0f18e65a4df22e4d12a4f991c745085f33d8e29839d348eb1c53,
  0x31237cc6d2641d1b61849c8d377eca45291e23d6a3f9a21ad4e23ca78b8f9284a70a13fa365797d264a4a921e57c1d872d10f40d4e4e893a1e81c1d2629caf43,
  0x41cf921e93b2c68a2e63852a3c7f1ce0652507172af20f0
    ]) (by decide +kernel))
    (br 84
     (chk 8 3 2 1 5 16 (p512 [
  0x44286140cd746487a628cc5d964c56140cd77c83524cd70d68595e8313513838991967d8aa3c659293e90e6b90f40c87a2e0e0ff0343c7cc6e4610c351f62aa7,
  0x288ed5531344d70b56895e6bc9c8fc0c659170f8391d0af6b9a3291a295a2f3114b1991887b2c4c995f250c8bb5e2a8320691a523442ba64688912bd34fd1a9f,
  0x27e8b1fac30fd49d5e4d15e650ca82a644c94b0f1324292d4761e09e87a2c9391b443449a35cd17f8a6b44498d9613
     ]) (by decide +kernel))
     (br 69
      (chk 8 4 2 2 4 15 (p512 [
  0x1d251b1ccc91ff192470f568cb1ad0f247195cc5c6560607ca64a53bcdc264a252c4da21c5133255a1a241c0d723fcb98bc7c4c4d17f97210c8fb46364661ea7,
  0xca1e4c8990e4936890b2470743d364ad1b31c9d388358cf4d2c25d0c2713e8579cd0f46cc74182dc3cc756be4a0a62a496a648992955e2761e48cfd43e3225aa,
  0x1ba2830a94933f85787b448c93122923464b5528988fb232329dcad9e0ff98b2d378788793b1d48e0f030cf3250fa491b07d15c7365a564a60e43d734981c542,
  0x20e3fc150f15a5c88a67c642ed9e7f90941cff44d
      ]) (by decide +kernel))
      (br 139
       (chk 8 3 2 2 4 14 (p512 [
  0x64212154ab50ce53c8c3e51550b1c48d0a5c986778da0c8ea067c8af454a51f277132d16593760ccb1942bc653fd9641a9440d97154783fa0ccb2063f9dd4f0f,
  0x1c7f94331688a1638ff192c78a82495b2d7c8fd18f2d11e83ad5198ea4c39898cdd4148e063447f99685a3f032bcee0b69b90a2965b1acfe81a851932d8e1cc1,
  0x65c8c59197071968c9422ca945088f48d969bbe411f3750903264a7658bb61b44344199ad1e41e262841a27350a3d7611596c720e11b2f9ff4921281c
       ]) (by decide +kernel))
       (br 124
        (chk 8 3 2 2 5 16 (p512 [
  0x24ec7c16a64c9e2618f2d2bf311a31d9b8a3aa2d1958771a21ba6c838f85a8fed153c6c25b1f948e62fa36878cb2ec93cdc3f976398be2655f451771b3b93b23,
  0x4918b45321fd035394d5ac7443e5a64a8a25b0932d8e5ac544995e4d9034b5274c8cb24cfa40d4e11d49937375144de52a2a970368cac9b91e5d8a11765aa6da,
  0x9b20e57a4cbca8a47a0e172709d669765c4d11e937274fe216419372d40c68a6e539373d93c3c9b96a23c285764dcf44fcc782d164f13296658ba97471688cf1,
  0x13741d4f0caaba8483ad426c9e1774b26cee4e98e16a
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 16 (p512 [
  0xec751507182992a4c245092685a8a285058994b49c594163a2862b2d0fa30e5a4e8ad28613196385093f8ab1cd11ae20c9b6898ea58d83e8b639dc4cb2e55f2b,
  0x9b52a36d18fc0c13d1e7f8a54c4e641ccf2d633cce4ea6483b0c8f99ea729267c2430d09a493a2ca9433d6a50a6e9894b4dd095290991b460649cfd4c43464e7,
  0x214ce328b205142b44a73ba0d4a1cd1b2e48d97619d3fa08bb84d24591764f453c6d07949faa08b546e3a3fd0f988cf2e47384b46465049930c6196450a164d8,
  0xd262a049cdc8384c9c87866d262b311a2659765ac744893a9b839092528ea1e4a51d65936d1232215079b9194164e4de1e770d129e1e8ccc4618fa5a90e59236,
  0x7282b2cdc47b2d493fc3e621dc13cff4d9424fd26284933baec13c7b0f0c294a9a1ccd72f89b52c6e46d11325390b23246507312ecee638c723298a1e32d8e22,
  0xa8a124cb59fcb49688f56d3253c3e0e0832e9cc8785d419fc32e4e855287f2a649d4a9fa0f2943c3f64e3f62687cb6121cc5b26c838d92746d1d3f43f98f2d10,
  0xc9654903d878c943d5a5088792d1551ead24c4c67ea1a09867d24e8c88356847a27194169250c2496842a0d42538731332d49d36475fa474a8abe2167f052d45,
  0x2a298a8483a325
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 139
    (br 137
     (chk 8 3 2 2 4 14 (p512 [
  0xd18f3710720682249ff2d50847cb5434f53747d1d5a87faecaf91cfc9692d3e8e232c4e94a6b1f58a0cd84c8cab5c8639ad060a307256a53e55a0fe8fc8d4e8b,
  0x3654aee4620ec72ec68aa54b2d05690b4184a8a20cbb5a8a0ca53d5587f32c2be52bb0fe3994e53caf5daae463367cc8c919f2b54654b2715224c835798e1263,
  0x33413244668aa5c8c4dd8e57a94918de479074dd196390725291be47ca46812ed5f0917563abe1ccc729c775d99a548d10a9a5abcc70fa2ecba43a860e32c8fb,
  0x17695a
     ]) (by decide +kernel))
     (br 67
      (chk 8 5 3 3 5 16 (p512 [
  0x9368b9218cb184809225ccf54a0c2a514b151b48a9f246ef23e445a2a1f3d53a2ca599a346128a89eaeccb8186d2755e1772d454cd548ff2744257681c8d1707,
  0xa4af0ab68a828f0af2d986478c33d41857b2d1f1af4b13241a3cc3388479f261a068daec559867f2128188354d2d4e6d0af658fa47d722bc9d1564eb144e956b,
  0x6224f9295ae4568630c835387723cc366aa481839976579dc4c93a89658d73145f8f8a493252b44309a22bd56cb0d65597d1e3449112268b2cc35c8732acc72,
  0x42be41fd124b45f919f24b47311f0f4c855a4644aec7f1123fd2d4e3e47f2154212d4896a5d2154ad10be3fda22be3252ccb2eccd478cb0d67324506c70a5225,
  0x52a1e43e9666a146597266976911569d14a2f85dab4c528456a44a23593a29ccb2aca1
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 15 (p512 [
  0x91fcaf2645054d3e66e4b596344e232e2a31c9d46e630f3243f90238a021fcc52a5011c662282814062aab47884a2b0f14340cce8fa0f2310365a0e55a2d72cd,
  0x3b0f4489d1a2ab43c4c50991a1f35324989a2274ab345f264a64e206aa098a7ca7c7caa465a641a9526899649ad449b242ec532053e49c3cfa10a809848129aa,
  0x728b0be5a8cb558ab4c8852653a27cab8790945462cc43463e65cdc7c8512fcb48a9f298c3cc93b840a7c731f2a92747f1524cad4c91fe504f9205314f926505,
  0xd0952a151f0f0a6a95a2a09274094132602838c550c8aa3e1eb524e32cc3409f2126a12accb63a747f8e62751b2ed6a1b4f924d92638408a6cb29e1e18b23515,
  0xa8490a813f93732ca563aac1b46720c932ad963b8558ca409fd4e32ca122aa7246a8a7e8da129ba950a2ec5d9873732c9fd0c848b932c868d9cc7ca2a30ccb2a,
  0x5d8a70918efd0fe5d8fd2ee8249cc741e532d1760cec746d424cb2427d37206364999622a93a369f23e7319577232363fc8f5d893be51b18
      ]) (by decide +kernel))
     )
    )
    (br 137
     (br 69
      (chk 7 3 2 2 4 12 (p512 [
  0x4be457c8e1229d2d31d233e61e43c52a7e4c9fed131cfe8a868a5705455293e553070991b6461768d94e9ede5f214ef9548a923ad131468b0d4a1568dbe62b1f,
  0xc88db14cb2b52963be4959869f95e31d1908582aa49187951404d148c3fa0a29cfca77fa942ac2e95a91212716390f54a0214a55b1ca929c9b40a571506f6889,
  0xaf2ce6296ad11052d4751b61e3fd532309d1964293b35b
      ]) (by decide +kernel))
      (br 64
       (chk 8 3 2 2 5 15 (p512 [
  0x59a2b524e878af49c24a755be41ad4e4e889174fd1a253be4c7049215f30948c63c5556314d128526345867f0fe2783f9ad4e8299a29d6a2ea61a24fd294faa9,
  0x8826c9e33a442958e48cacc3368a72ac559cd6a24c46d367331d0ad115e2bd4a4894e49d0f28aaf4d92365834cd53d4551d48c39cac8f136af18f454987123e6,
  0x1ac1b5424ea4cc30849b5426287335a0cab1568d8ab6394a136cf41cab09ea54
       ]) (by decide +kernel))
       (chk 9 5 3 3 6 17 (p512 [
  0x124443a8487906a2a3a529f5f207ce455a1fd4e3e47ca24a53e95e3e5154cc04a1478b9344f908e11d7666887c8cf9cb8bb56a2a77172688d122ac33bcfe3ea9,
  0x1d35bf512645512455a0da4ae0e8a9ad4e4152910665a951515a8920a913e92341cd11a33f1865d9562ecde1f4fe6b037cfd864a62a39a4655a0e87508a1a0f0,
  0x1b1a226d925aa473f2725596a91c568af9122618852870f07f08672ab23a96c8da224641d261fb1d43b45721279598e4d57526485a1b45060d6a3b2d68a03391,
  0x977430e25094e93282508ad324d2c7101378cb4c8553e9dc538ee6394324c1550aa2809fc4c8712bc50944daab4789929cc73446795e63c2415f053253757e4f,
  0xe2c35f3698eab24f298a90531d1f49d292ad7957c8f98e57e7e614cdc7d51878a7648a749cd457e6a8ecde3653cafaa67f10794956af18f9aa2a3bc6e5661c27,
  0x70775d8ae5ccfe3ed111d32d8e9b93a4d90f1964dabd5615e52c9c3b8672be4e6393584aac6690963a76f21a49aa46849094f64eab15737af887c9c93a3a8f94,
  0x27558ff42a94fe4149ca0b0f0fd3f96a1431d36cfcb0a5a84a6a3122e9731d9c8619389ec150aa514b7fca6362b6871fcab29448eae488a58da4e4d61e294fe7,
  0x7e1fe673149199e7316a43906a509b3585343a843995b7fa641aceea725a57d4a91aae1e49d0f1faff4a443c87a0cd643a84b524c50a9c63e1eab21e6198e52d,
  0xd5b49164fa1f46b61a0c8a86eab16a4892741d8e31cbb284a73784993cbb2d4c72b624d76a16785f33c50a14b509b67aeebe48cc77f83d21cbb3fc992d49b296,
  0x2849109123d5a50c243888a919479ac4b50b0c57b2c12d1e5294223d05659867d1422bc9d84a4c508ce57891122ad286120d695a84c50871a
       ]) (by decide +kernel))
      )
     )
     (br 67
      (br 130
       (chk 8 3 2 2 5 18 (p512 [
  0xbef9479226d21e4e9dca0ad668c7c3b99632c8e8b81a645c9a21dc6b1865d8d6110b9419163e29ad12851e10ad13e4a1838f90d6511b4895383b9cc8f1f532a9,
  0x706f1f4c32d8e60b65d136851fda220d8ea12aa8f877808c5388a74894234c7f11e39cb448c897f91f0f1ae3fa8a7fa2da24748907d69c8c6ba862d8a0cdccb8,
  0x375151229ce24053a01aa527522f90e2309369f844aac38a6cda15749458478b244b454a0e28508e8b5c93a29c368c31f1ae53a0d230313a4185350b68a9596c,
  0x24e8fa1e47d0fc7a6a1952d4a4b923d4e24489558488ff3735c47a9e125d09e22556399c445a9a9b0a2809274254a43d2949d368510a1a24f09239a2cc22ad
       ]) (by decide +kernel))
       (chk 9 4 3 2 5 17 (p512 [
  0xfcfdae1af0b48c9bc0e8622d3549cd11170f53881b245abe440da245662a89f31d83841c6d689355ca0c345563446b36886771f4619f2891a2344da44a3d9aa9,
  0x599a13ac314ad114a6115e7d1a2509865d95e659034ecf4cd4782451b9ba843eab417996ab41b1c9f9fe85a1e21ed12b4a14791546c47c0c46d03ad8feff0ff3,
  0x364249d324d10cb5593b4b46c4d86b9b8ab658d1184be4196c81a36296bac3ccd14b93c2496c2d1ba494304d032f8194c3418aa3cdaf907d93a6e819152ae7a8,
  0x9b295a24c94e266128505347a8a55abc529424c8a73299a910a137932539229d3b93d314cd0b6a299b370afa29cc29e3e6baac2894e4c9229d4590922c45d2e,
  0x7336473584b444e5569f9234c8cf27f2741c9fc8c81a4f1d20e49d1f0fa590f10f698a5a8a130310b3f9e8732ecab29c9b136559762ac1f85a3a8f278d133499,
  0x714f2349c98aea9693f9ab34a18ce16cc3524da528a53e95b29e6223f357ea5b3d8793d21455c8c29e4e35e46534856689b97e7b2905294262cdc9b938cd968d,
  0xfababfc3fcb923e7eabc0c558fe808b92ac939365b30c8f81cf63a2ad233f4993fd010a72e6073d8f96b48c9694198c9c91c0ccd838a52855122c2ee7e45dd4a,
  0xad2ac9b21ec329c838dab5238b52b4a53ea2c64a46678fa2744eae4a726cda27e678e6d72763fa7f0745c2440e6ea799a2ad4b26e4e34cbb49ca8b22595515bd,
  0x51447a7a66a64809422753d3353253d047d0a239b0ca08992e4592889929d2230c4c94f6b389b446596538ab174c32c8cb164b9668c3059a0a6cd732ca79e8
       ]) (by decide +kernel))
      )
      (br 130
       (br 76
        (chk 9 4 2 2 5 18 (p512 [
  0x6a7e4e52468a4f372761f07081c75f240c659366d7f891b2c81a6e1e26e8d956f948c62984af8f8d143d2b83a2c7c94e2466d41c8392d91ca501688d13e4faa9,
  0x84e22ec8d94159e7e919f2174199fccd088cad113f4b4f9a098471449b434696308bcd24f95d89d4ad5e314cd2ec3fccb3f94b29923a2b44279fe58eca7c8cb3,
  0x9b9f93d4b496a7a352365592dcaa3af99198106af94792323e2917c9f95e7c974689ad42284d123c23da24f1a24e9acca30d3e19b6127ed11a21793af916a9f2,
  0xa74ef2311e334c23b8552ec2829f9f255cc91fa29fc5d8fe67688e24fd39424f91a21f4d67f2bd422aaf95240a4fed180a244d8d73ba3e0a4be43d1b52cd62ca,
  0x91b5fcaf5589f5dc7c246c22752d46e022ed4223a21906157032fa445119a4de3669a3a4ae5a731065155b43d039ea15a24041cc6b1750a96a3ad11a2a10f92f,
  0xd32bc95c7442b32a594b4dd4f8d82e99a81dfcc69234b2bcee5154f137092ed0b4f9795a63b2726ea1937969378e855cdca78dc3c668cd1acaf4d
        ]) (by decide +kernel))
        (br 69
         (chk 8 4 2 2 4 16 (p512 [
  0x71ac4f2a25c9a30f47d4a3450f839017caa4524fe4ddf240d9e1ac7d26e29f1b4776235d79a4a94959aecf7f87c8874f4de1e332f94ae0e11cc52ec612a63ea7,
  0x4a4e9dcba34cbb3447c94b1b358ab0ee4d8d7372e61f1f14a31c7d3fc9b488833149b1fd022486b9a24da94c5308f931cd13883fcdcb931e1f07085689222e47,
  0x313e4e9fd964dd23247034dc3c3b9061dc9b114e65d903184b9248d126d0a2ac6138859136558b25cd344e972850c257a0671668228a52bcfa0faf933ce2d71,
  0x5285299aff65ae4368865a9fe919721fe81344429ac5d52862a94b9335221fc3fbfd568311d7c89f528d11f309678572ed2d40ccf7fa6c3f9728195627cf9247,
  0x11b32c122d16b996770da65a466787cb14d13b9c4488cb4f830b4481206cb1dd4a7d206
         ]) (by decide +kernel))
         (br 84
          (chk 6 4 2 1 4 11 (p512 [
  0x14059646cc71970f4190f3363e284d127f0f83b0c808b235aa25248568ad41a87cd3cc31983535835509a27d1079c90a3689e1548913d075c84f488f9224faa7,
  0x48d0154428cd428a528517243c6
          ]) (by decide +kernel))
          (br 99
           (chk 7 4 2 1 4 13 (p512 [
  0xf23b871fd4583a3c1adf267a320d18ea32cf95a0e27f0957865be5072e53e2858642556831372822fc1d8a257034648c8fe6b508d11421fc9639974309ad4a7d,
  0xf274a11720e29f2845098b2d43e0e24e50c1e56d10a183972c327e52c240da514b66e40d9625a18527377c8932ec1e894b450952cad459f849a84a5678c524ca,
  0x1729
           ]) (by decide +kernel))
           (br 64
            (chk 8 3 2 2 5 20 (p512 [
  0x2cd1728787349c938c5535f36114e559744f9c44fc3d6a0a569a1ea72849b0d75293666942f9428851c49f4e842aaccb14d4fc89528ee3985d55996d127cfe6b,
  0xb64fa0657ae484a9484a74a74d93c1fc912acba2e49f428c5388689b4969a22ca0c891c56a1c485277412d4de10665a7c7126c913e88324c5593e57ae444a761,
  0x9521e9fcee120399842b4f94e338b6b5284913e9744783f89a8f1cd4a4e9725387d224b91a68da9c47abc9d498ff1fc7707f93be47fc0c7ca068f11f0f558d10,
  0x69a963087f3993634612538f955a144e96a1564f8ce38ad4a114e9d214be5c8a727c9d488ab13e40d4b38ad4a1398f957857b14c22aca12449d15eb90859fa47,
  0x29c81ad4af296a2935578ab5a88191cd30e74b26aaf11e5795653ad69a351ae55936819245393e711032493e38a746b8ee4794e06aa723d567f05cb44b5
            ]) (by decide +kernel))
            (br 159
             (chk 8 3 2 2 5 15 (p512 [
  0x718649b5d3a26d07212af274c35ca7c2ec5723c5f629ae23647ad5360a48a296b4cbe418857f8cad11065dc054a26c715c89baec3fa1542594b39a6f93fd3a6b,
  0x1cfa1c542699060668fa6cd30dabb1a6838d8d127a9ac6d0743c4ae36839075de3a46e9f291a78ed05fe35d0343c1d4c236aec34cbb2e8712949e66a151e41c7,
  0x49a84498bb4d9965247c4ad1f81a8a9b8d941334932d4d34e84f2bd1b15e4e942931a2d315e50aed1e0fa651366695e50c6c5082f974cd36a3d06f924e1c7024,
  0x10a33a0cc323ebb2e8b51fc68942c32ec1952eb4509a5a0d4a1122f9b47d1dc91a447117261a15365154116a489b4776686f126699366d4ec0c4d89598a9b176,
  0x4896a10a0cc30278d5769b0bb1a90f2ec8f2ea847107f30d1e244514191b2ed36498d71fd4285112368b933b343441f41986
             ]) (by decide +kernel))
             (br 79
              (chk 8 5 3 3 4 17 (p512 [
  0xccfef92bf2b1269d13a95abe4f071863a91f4dc4d8d6419ce364743454f30f12a0cd5fe186a0bfe06244af5c853b2d3a49d4f10d77142a513a89176a6c1d1f0f,
  0x56af7f861479095c8c32366b4ea249a8a12e4ba3892dad8d158c1acbf2714d9acb54a4d64623c5e5413991e9b32e837c8a69f34181c7c2d4f96895e196bb1761,
  0x832ee4ef910a2bcbb1642ecba851ad425c8d10851d9448f13673308bb48a9429d092ecc35090918a6694a4ec9cff4890930cb5389b43f86729c6d272308ba7f2,
  0xb90d34b5a295c043e8ee4da45030a71ac5d9aa5681a84848ffa487329cd39aa5649d5e8197c9195e698d129c284c2bfa1657a4c918be398cd47a869b05f3095e,
  0x24e7fad4
              ]) (by decide +kernel))
              (chk 9 6 3 3 6 17 (p512 [
  0x849d67a1e8f052c9d1946d1e3e59e4de1e57a6e123449d2242399c67871224ce6991e4f1063e50a3b93a6b032b44c2509fc40c81b0d421ac4f3084f48aed4e6d,
  0x4195cb4244d14d9961250667379494a45dcb50f0763389b19d1303618c515624cd37ca0624cc34eb5c678f93b8a1294cf81a0c50868a84be58d4a4484ebe5ae2,
  0xb52442e8fe359035d833a0d0aa100d8d8211c4ce46d41428911ccaa9b0831dc7f2e823cb248b633d5350aa5688d1284af2745049b2744dad6078502934d8db45,
  0xbe53a21e7f99e9b29440d8a8fa9c34e02969bc6898a509f44d9a61f29b24c9f094891b0ba3ea844ea442e9c55e7715e33ce228aa22ec731c4225f2389293e646,
  0x956142d108e6799d7622435892a11a250a94fe4046199e33c5141cf92e8d135a02a105116509688597ca945089e839f2669c50a29c19a84428ba5fc8f388d344,
  0x1a45425d09e4d8670e644aac8790944a6d6a13641b34cf41ca731522710be5c92247d0f23684c8ccf4d83b1cc8f2e44acd6595285911440d065d2ce6b50a1438,
  0xe62ecce1cc75bd93c1656b2b0b5398b2508a12dc0c4494e529427f0ea26d9a198a13ea469a350fe449062c922122831acbb224329fd4e0e6831fc89559032568,
  0x129489f2838508b3030aa3e93c6b9ea5a0ab2e4
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
       (br 102
        (chk 9 5 3 3 5 17 (p512 [
  0x3c247c98eaf2746894d41d12136f94fd07a38a993af93267b2d07cdc47ca72694c4ab9bc6cb6a821fe7e3e539389065cc7c3e49b40a3e5c961388c998c551f0f,
  0x6a4d5a23f54d32523391569b9a25cd063e3e456ed6a0c7c5499445606c70cb9a9f24da744dc6c489521fa774c937849410aa9927606ab989310ab50c937c93e6,
  0x3e53211d4f4de6b2d658f932d1533d431372aabc94c1baadf23e66b2d13e819035593b234d8132d196be4a9b260e1724c93e558d13e4ab4dcde3626ed122b612,
  0x1a28493f6bc6cff2831f9a83fd016b972830fa405965cc5457a4e358af4190345c1c40d06449295cc7d53231a226ad1969152725062b233e43458e2aca92d5f2,
  0x3d366e4e9075ca7e12324f953c27da2d7156ff8d8af26ca4ac3293fca0ae44d857a6c6b6b99f0913640dae7fc6c8a972688fd818f9579771f9f8bb53c94b5ccf,
  0xad7314f440cf94daec95abe3e136559726bd04b5252488ab26d0245be48f97235dfe93a7e2a13a55937032ec83a2c67abf2b29241916af20e5bc2ca14813f49,
  0xa96b2069ca034113622e032d10b4b5a2a790b406833129a1768b26683158faac5acd13e64e0e6bdaee5a4e8812752b578af4acd129703459414dc4da8a7d09da,
  0x13ec5408e31509b2a5f24ca2636b51ae2bc7f08150492a6c264e23caf31e360d19398f09405030bf0b217411a27ca3685cb6622832731d034ac6b952639ff2d8,
  0x9b33df34112d4f88b6ba04718a896a06f941c6890322caf398d11b51e9b25a9908f3690315103419a2a98f894c250b4e4ff1a25d89bd15361372d4a63ef9192,
  0x115116a9424549169924e8a91584a3611c731223997c8981a6c9f95e6b99e12968a02a0a3c57a0468a826589f2a47f40c2cff938c9
        ]) (by decide +kernel))
        (chk 9 5 3 2 5 17 (p512 [
  0x3c6e1248d0f47c9193587a7cf91f29d28861c3d0946c84d1461dc4e22471b426021a6f931c638a63fc3d09838a2be462b1c7c98e718a8a0c3c68a5653515728b,
  0x44cb314fa2847d2e4d14988dca4c53fd3b2c27ed065a23ac34253a4551b425924ad1b13741c2556c71928e94114e298fed118e8e9f2818792318e68c3dfa14a6,
  0xf227f0f3f5011514fe1e809fc4749393a741af3793c246889bc3d2356d764ec6d3f3509ba85a64f8a14261e213372949f3392b41c50469b8a4eadc3e863e4813,
  0xa16993e52a04a9a4e8faacfe1fd0f11d83a1e50b4d3af91a67ea1e67a0284885314a15d91b54ccf23ed31fa2aaacfe176d35049bb1ea98a526e7e34d3b0f405,
  0x8d324f0947cfd4054143d0ad11532ad1ea2909949292ae4629e3e34c43142991bcd114e4c9a3010ab93a1f094288515487a02d116434d0f2eccb478ca6d21e9f,
  0x5232362961267a3e0968d9571d4261e21e80a368909e3b9b487b3c46e3a94cfd092471f5d84cc6ca9a7e5bd1ea0c3d2b132fd23b011aea1a5687c247ea1f1f3f,
  0x16b274b
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_7 : ClosedState 218 (0x6001000082000000000000000000000, 0x2000000000000000001000001ffe000000008400000000000000000) :=
  (br 81
   (chk 9 4 2 1 5 16 (p512 [
  0xcb44a78c54c8d75ac56564648cc741ad77373e442a5ab1cc4918f996a3a7ecf44185098aa6d5e5b41216344d79685f81d147ca9e8ea9aa29033e48ba0c562f1f,
  0x44448ee41be46898b134582f8ec5ca0c5c8c14c5a2275f3270b56894262cb466a065cc568222cb91bc5c9acd72b65c95235899509ae450de5f05f1c4d6629425,
  0x17d275f18a5c926af93c4c3e5525ad19454345a75ba98a918a49d0e66b445299a5493748d2d455f2993b81de2cc5a646f07fa36c54ca0cb5818a50ff41c0c6bb,
  0x10c31c818b9adfe8317660884a95670fd2ed1252860d3d8e45b162e7f8424c5a5aaf175c85dc5cff1f284a74549f2855086697c509a2a0aed5313b0b16a5098a,
  0x3cae9f272bcd72f8aab44f940d6f1f24b50107699285a254cacfe1bcaf2b29ba970b05f4254b4b42fcdcd7a79ac53cc5504b568916224a154850d3e6e7f8b8c5,
  0xc3153292972204b937c9c458c1315421bc8b5cc5c3153245bfc3b844a4e2e081b7927172d48b7f8be68b5c7c8a5abf2b15d0b10e4e579ae40ccd2de31ca599a6,
  0x17
   ]) (by decide +kernel))
   (br 143
    (br 158
     (chk 8 5 3 3 5 19 (p512 [
  0x13fe5b412367f9a6504f9155b79ff275151b28eabcb60a1f2c948c94a634166cac5aaa24ea6e91847d062a2ee5a55c7cc55511772d6692d35a264b68a455fb17,
  0x74cd4c44d99a47819ad0cd81a4eb38ccc0d0f82be453a1f31ae903122608c182aeaf9089819f34da88cd19b9b19b032ff0544d66334ca8cda6be62a3345a98ad,
  0xf94c53968843286a6ad694c1523818a8a530317f2bf3767206bf95e871ae4e10ef94c62a53c8f3452920b9b0b645a2691dfc87cc5671d2a6535757c967938b52,
  0x8582a1e66d349b95f29938a50da873362a49caf2ec4cb365a31435a64cd49429d8a6ba2d3af908b1fccd41444df2bbe6e1e1a3538d94321ccd81accb7aa6bc8,
  0x1671558da1e495294c6068ad4c3690521c155344d4599a3454fa9847151408664c94a6d122cd1a26099a87818a78a52699b35
     ]) (by decide +kernel))
     (chk 9 5 3 2 5 18 (p512 [
  0xca4e3f6367f598b51dca50bb2ba56e64c987be4b30cd275f2969533e5a31b2bd1624e8dacc9192d52a3a5ab4464be44ea855221735182adaae918c557cb62f13,
  0x5a8e95346eb2a190428a868f3692723a66d8d1b192669dc629363b4092d19c29c4e334ef0f0fda98ee52c9c9a99a7ec6c7e94e294ee7f689434d49a9f24ec6c7,
  0xcbcac5a9f2a893a59889698f92b6b387dfc475827c99a5a91c12759dbcd3bf88e22d772d256aaabe830523a649824e99a274cd4c84ca4a7723a5d9924d59b5f1,
  0x63b518789929ca91325d9ad7b34c5d99a5a477335a254a2c609224e891668cd1ad52b30f9a1ab27fa372b9694f29eb33068a305350ee4ebe41d83ba054e5cd5c,
  0x4b949455494a648749439d3495ad6ff272be3a4d452c94448cd9aa52d114aa92ba92a524a527669514ebe4a6c766e2ff371a2244a73693b3514e6894d2764a49,
  0x495e3e53b411fa24b3748d41819378ba372998b3440c819a29392536d34a7b3459a069d9a89d3354da18cd224ad91668d454f19a4ea9a95a4a4a64f437c95d54,
  0x81a0a64a086d2b5f23e4ad4ca462a23c9b21491106459370b2469695e9c92da792d2be2ef9344648be8aafa7ca463e4c9878f996a649688b454969765149d326,
  0x9b4888b4049110322d17404baa7a73411927e9f30f0d187a36929168bcb56645c4593a19d0650537034e4fd2eca095b599730f9182cd53012c25aa824d95af90,
  0x1d5a20e2ad2a503345761b5930f08db149d7c91654972af0ee22d5a2829bcd468cb5325489d2d44090a994d85f64e4d8ee811c4852a4ad478652148335c4c9a2,
  0x29a7ea46a532445ad45391250a74b98b5448c52254a6895247aec7ca069b8bb3264a4b69e40c8b2a56b1b2fe2d606598548bcb5
     ]) (by decide +kernel))
    )
    (br 158
     (br 142
      (chk 9 5 3 3 5 18 (p512 [
  0xa6384caf74f14b46d6f5998f351970318e81c9452aab538787ca830f9b9ae40ccb43c2961e399ad138b8a74950f1970331c35acc7f8ff35cac599827cc5e4e9d,
  0x834f49492a2caf528a114aadb44bbaaeb38d94954cc73fe2a8bc4c4adfe9b88b23cada6f53879674ae4e4ad431968781817526c535c8f0d187a2a6b44e2eb520,
  0xb63450514bbf85b4156f24e9e3e505b196393acca0a4a42a6c4594a42a3e86336c710e8b1a263d4ca58d68dc5e6f0f29e54d35a18c74986f22c31d274b42852d,
  0xe2f5356619caf65b14689a633868976a723cd3509821fc32942174651b48247a9d0e52caf82a969e16fa7c8c24cbec8d1b59d2553166c595e1a2599974f98c5e,
  0xf829fe33a02a729e7f14d828a769c9481aed4a40d693062f270d77c98e7fa2e1277cd3caf3fc6ba2d1743c54938f922d0510528582b332c5c88b3450e8285c91,
  0x91a56ff1660fe2970552b45fe63a2e31c639a7019bc6c5c9424c9237f8a7266063047fdfd4b025828c1808ce6f20a7fa650a14
      ]) (by decide +kernel))
      (br 160
       (chk 9 4 3 2 5 16 (p512 [
  0x1a64a22facd2e4874892d5085099c8b2bcd340c4c89a7fa2f2d1f2beb5a63c9c42b03254086f4248b23c50b14b522e45a65032e80ba8134c5cc70cd93be69b15,
  0x59f2438948d2811a2b52e860d74f92fe579f30f35e0a4c4c77f8caa649166cb4609f21046d3fd3a24e87be53121f2366842c3cff82882b05235ac0c4c96a1168,
  0x93ace5213a3599b272a7179892724e4791731c2faf9ac7c96663b365709149598f922665b1d670da31d0a1fd3ab393909948304f9b7a267fc9e570518a2d4a13,
  0x45c7c99245cc48ba9264c961e0cb7ca9e21ccd3266214f9ad8c8b2764b0f59c8c60912408f931ca7aee44acc4089959e044cb2c6696a63a934d93836c5c50d34,
  0xd6660bf4648cd2743face4f01182578b331cf9196576b717879fb3108bda4ff3f64f291a263a9a9392910ac909d87a6566535f32522e1827c9a317938a7996f9,
  0x9d335674ac56
       ]) (by decide +kernel))
       (chk 9 4 3 2 5 18 (p512 [
  0x74c9668f994a272d8b93514d1a566819a29ac94f929ea8c5c648837c8a1314a7acccd8bcb61e1397c98e1ae4a66a6b0f44d294acd72a23e4cd4961ea5c5e6f53,
  0x687cdc63976439822659b2d0d643d4a1c93743ca229ed221d13508cd3065a9d7cc5c334b38d8c755d094c46295e66a52455254a56b4b29e4795e1fcbb46cd62,
  0x689353e56653535639ac2649d4b5f2cd98c3c336d25a8b53f49d21313528c53349399a92d2c81887609133355e40d1723286336462b6919accd286630f0cd23e,
  0xa5ac518a5cd0c7ca3d161f3434dca6c951548e0609a4e99b230d13069ea1c9d4d19a4ea5a575039c8d132c8984935a899b21ccd489a56610653ab69693af9142,
  0x51b6b97712784a5b134951b63cdc2471b68a06ff069b28a732c8f7c95f534bbc8d2d26a7c87c9fd4a66b44ee1dc96b2c66a0c529f29aa36d14958e44c9a91391,
  0xd1a46499634b1d6720a91acd1bb2d3c1dd157c9663463649d393451b5ecb3918692be59a2a8dc9e56d71137ca361f291dbd5f8188fb3812612f94154d958d341,
  0x508297c6948eca7c8bb9f25fa18cd3e47cc4d0322715af9fc5d99a5a8c93485298a894e5f28f20a31ca2cadf2af04934d679a8b39192342567948d34169a2754,
  0x44d2b2276
       ]) (by decide +kernel))
      )
     )
     (br 142
      (chk 9 4 3 2 5 17 (p512 [
  0x3c3c63cdc2cea568972a91659ca6ab38d8732527faecfd14f4e525a5a8624471556cb0f059aa98a5550624d6559c6c5cabc639527c9ff1517629e1e7fa3d1713,
  0x6b689270f0a0aa75b24e1f25638a9b44c723c30535a8c3c5a8a563a327f8a154cb57630445d4a60b1c4494aa9272f95787f3e4c73fe2a2d4c71352b6d1a98d16,
  0x4196792916c79b89594f272df3743c5352b93a1e43d2781a249ca5a0fe87dfd4b939aeb3a0c14409a2608428773fdf5662a2a72cb5ba9854c5cff0d1a5bf414a,
  0xa729908f87a2c599a2d7a18d717f87a4ed11dccc8f9939aeb30af879fe8b24e65b1c7f9273fe8656e972b9684794d4051995c9c3baec7cc3c7c9fe5ca568b196,
  0xca7a3696c9c8f59d2c3031b7f90f0afa7a4e929aef940cff12265916c79c8bb31a5090f49c93d2c4752b4459d2b40c9d6587c94b2743d1e29536b521e93a0260,
  0xf3f44d5274a54120c5d035397b0ea7caec7fc0c4e5254c6870f14e41c6c658a6af4797f14aaa84324d734f16f67efe4669f4303bab8feada9c87a062f8ff1735,
  0x2d8e35d1635d5243c77314fd18e65c5da21f256d3ccb35d6621e7f9de472d1ae9b90349da249d6a5d9161428db5c5f50c63a4ecba781f3f8f957a1e24698ab70,
  0xa263cdd2305f1fc8f8b98f1b22e63c546386b1a2a1538d14d8bb3451f0f23646dae2e4d12851ea910f5568703155284458a160972852b61e6bacc65877205f23,
  0x1
      ]) (by decide +kernel))
      (br 130
       (chk 9 4 2 2 6 20 (p512 [
  0xcab6cd4e91240c4299a5a90e40cc78c8a1c0cc784c9ca1a9f0f0895a97266c969a16657d0d47059c4d3a5a899658f9a6c9c42e4ed70f932d4b5364f2b3fe5b41,
  0x6d2bd02405329d7c9ff2d21684a265788559ab624cc0a8491264857c82650b4264e812069143c2e509939ae62acd5b6696f2ccf92bd0f0ee8592210343c9a817,
  0x745ee1e4790f45913638cb1a2892855251ca5c9cd7599475154d35d371a68f958992442477f2be1e6384993a9445a56b51524c9275a97f31d274a54b370da578,
  0x6d037acc95a9e4e2564d5435152534d2311394d2d657c850be433ace17271a659b5e9e099495ae5098ef92a55e7f9232069331c1f33729e4e8da27352172587a,
  0xe6b8a14296a16a50c9cd7a6c95f22374f2cd394dc50ca93999a2a55e264a13f85097c5aa65032cc8947c9c4890ac71824dd1b48df2244c12867248ca192c3cae,
  0xba928c8a934491449833721f4316b3924f2ba68911fc85668b7a6f2312245902cd14e5a9034d246a699a14b61284c156d3235d1635d5156d4f3513940ca452e4,
  0x245aa5663e4be1a23b88b1a240954e242be53216735d0f68accf91f2991f28b48b34958d149d6992a329a8c760ab626c9ca6b2735d6653d2722cd710331e4a3,
  0x892d4214b9ac98243d27598a5214b949d130b102549271
       ]) (by decide +kernel))
       (br 137
        (chk 9 3 2 2 5 21 (p512 [
  0x2236ff688c546cc7418ff53966286ad2e4568361f24f2a4fe1475966aa49f34b49acc7e95a144ba83166529527cc544e90a62a9e1e1f25dc5c315667cc3d1e8b,
  0x3c4794fa9c5cffac9151675f23caf16663b2c638d14ca6b0f3fc31582918c759c5e825fd4f2d259a9e91c5c47cdcff22a5986d205493fceb4194cb4a19fe2957,
  0x9383e53593a2ea12461251e374f3fd5a26e54a4614e7f598f92454b274e51b0377c94aaf3fd3b2924e304b38b9fe9188babd371a2548a5ad32759ab7539a8a9c,
  0x16ac126aa528af90f9a0c8d5e4d54b0f9b195e2bd4a4d4f94ec9e4b170a94090a5c8689968a95f273fd3220d2249d664d8f92cc91478b30b2a6af92cc7c99351,
  0x3aaa764eaf132639a243cc7a0bfc53885245761f2919666f55c504f9398639770919ccd274df27a789ab1d657f91e344f91099aa6ec71f212340d066a8cc9cfe,
  0x75f2549a2a58795746c3446f7c94b27639fc46cda54846cda3bc9c5399666acca93fa3c3349d3b91b63952142c723e4a3e45497291b3462ad4859f2a51f29192,
  0x48494654a33433656506a691be452d6348df252a32b31f28daa69e2a2b348cb28a73450946c36ab3519a92750d398abe449f3668952224a9344a13ba64574672,
  0x29542549a27706d7ca9d770f2568d8bb0b57c91b31d9a04157caaf946d5a1dd1b31d3a18e4eaba689cd1b958a1b1d674f9397c314a17c87cac741465664d5375,
  0x286c90cd31d6668d064a1cc7cace462751b142489a258d1b33accb0c8c489a2a52d2338fd60868d4cc152d1c2aaad7c98246c3f6c66759d466a1bc37a14870e2,
  0x3e46397629c6bc9a4619d663e4a90cf932ed232cebf272822828cd8c455f2731157c90964b1e4e4e636
        ]) (by decide +kernel))
        (br 67
         (chk 8 5 3 3 4 13 (p512 [
  0x1943819a2cd4d94b48c60a5a8d9dca729a46d0923d9a2a27f46c8b5687c8da4d20cad11ecd96d3c1feb2a7917424c1a5a065244b2e54d0da56d651647d0d670f,
  0x4a97c8f93442e93aa10a17c993310812958a508a568a074b538812945da074b334629a2819a6f914a648d24c5394d5154b5f3430da53e96a7478819a25b19ca,
  0xfc4de161fe8593c77a587cc9c53bfe06212f91933729c50e9e9bc5c34bfd760a7a79672735cff8da3c8588948c6f21642d3a48b1c85be596af0c519d4a6682f1,
  0x22cc7648fd4b47ea52a1d2c6bb342ed278b98f151278b98f19a0bfc9b98e252cb93965344f942c5a922548d64eb3468916a59964ba78d129c6888153d04cd7f9,
  0x3e49634577171f22cd9b270b3939770b0a735ccd8b98e116f942d671b0ee52c21c9d8e142c70deb32d4a78d9765f116688b5
         ]) (by decide +kernel))
         (chk 9 3 2 2 6 16 (p512 [
  0x19771b4789397232cdf4f1aeff24e264be7f0fe3252d8b9ae7fa3e2a0ca419232cb2c418d132453a7acc2c8ca388d126507311319ba6c2b8fe5d9378da3e1e91,
  0xe4c52e55e454f90bb7c8bb34c5d0347847967173f86bc55fe8b17639906808cb26cd711b85a2e65d3cde29f2729e939fa8191632c5cfe35d1b7f88b3f52d1f28,
  0x36202b5478b52ecde12928902f92366d4ca144252525b29408808ee7f0719aa144245a9a932a0a05f207f28be454ca6620ea34acc59d297ca06469d0776b98e3,
  0x4dca98d95a12540aa5661924c9c4298d75a9325ca0425b2780cae2a2a4990e24cbe54198a3c1f2265066889940c3ce6478b543d5e9b0711448a2056a5c8f92d5,
  0xab45697622ea9299a25c9c45799643cff3b8ad103988e26892d7cb2cfe1963bbe5154090926f0f2130316a4dd2b39c6d06991324a45dcb62e264a926b65878af,
  0x262649d4f91063b9234a4535c9a232d6a810ee59
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem m1_sub_8 : ClosedState 218 (0x6001000080000000000000000000000, 0x2000000000000000001000001ffe000002008400000000000000000) :=
  (br 78
   (br 90
    (chk 9 4 2 2 5 17 (p512 [
  0x395e35e7e7cd74509ae57916659ce5a22c6d26e91a043e546a71ac7c88761a3e361633d27a5894a8f10ea7878f9284c507329d02cb08132d8a60a4c51a7e4f17,
  0x4e47c14609ac22d4e4785f51c0e7a58a7c37a46b7ac63e5230e653a8c91cfe96056cb284458be53a8c29cf945851368cb3fc8917ca140a1e063168123cf91ae5,
  0x8b1b51224c7328c6b146d311b1a88ed2caf93b1428c8b9b88b0988b21efe8da9d02f902b0fb036b8be0388be5d62a8ca70936294f2720e2664e8f828d71ae5fd,
  0xfea126c7d06923cfa3f88f49c4c26d828736843cd6c11629ca0240d1b43d8262a6cad458a344c82a2651146a102944d8269539034e4bfc3cd349c51b3c44ca2,
  0xb2b6967d47c8f36a1c4d82f0e23494a9b224b2538389437d22c8911660a3a8da9d02a31428989b33c8f34cad938328e69b1a66b8787d2644cb14cf8f89b144d2,
  0x658471928d753a2c9314a9b1960e27d182a0a6cb22527f1f4a124d02b11ae56a3e22458b3c2959644a16130cb33cfa5088dcf4cf42d134b4089b224ad28212cc,
  0x61982711f4a10aea72248e8cb3fa044759e9b89
    ]) (by decide +kernel))
    (br 64
     (chk 9 4 2 2 5 19 (p512 [
  0xc65a24e06cf25a67a9c216c740d9e618cf30d13190b181c8c49c8563936549862ccc326e061ad4f0f9293f47cff28caf1670f0b35190ec714ec518e3ea4e2ea1,
  0x7849cad3b42c9b226b31464da140291222606c714641ce644b0c43d86a78485f2b6598d6a324c1bc5f8198e8d8b19695ec310a2c50b5044dcde4e23e84be50b2,
  0x7109326ca338be4fa65d051a6919fb1b152619666b5389b21c8998e26ce27d0d6a719e69a4e1e17d4f5866798e872cca099e4d98653a8c2cd238c8c7298fe6b3,
  0x84fcf4af33ca218c8b1acdf0518e158cb35a1c6ba8d12d323646c9b2f883a8dfe5790320a588d6498e631e6e5f14607d8e54c4c248d682a73010c394a0a8e952,
  0xac5a5a2c6ba36459271dd962c845a9d0e5187117d0113e4767a3bb2c318e245a9c6b8b6a305b6b99663a1cfa22ca90f91ea9cd714e6587d639f34b3f4d632c3e,
  0x6b13e3f889314396694e09a8096d46504a718e6b99a2fd2cd6b32bc7321e8e9123991d0b27322732212d757a6c599ae6288935cc516895acc7125
     ]) (by decide +kernel))
     (br 88
      (chk 6 5 2 2 4 8 0x54c33eacc8190e1fcb318e599d43f9c4a65925a8e8c79483b97523818b326c818fa3fb1e4e17ce621c7348c619750af9 (by decide +kernel))
      (br 139
       (chk 6 4 2 1 4 9 (p512 [
  0x81a243b98e8707335a2681a3c818e69311b6194e9196687a142bd0f43a2644d6621c6d1f46b499443e97221ca3618c72a481966a30a996c4e3a75
       ]) (by decide +kernel))
       (br 80
        (chk 9 5 3 2 5 15 (p512 [
  0x874b818e66d212c2ab69f98735828c30c531e368593657a0e8724e1f4591ea62399ac2ccde14ca31be1221c8f5386f1ccd34250a5d7c89321c829fa899455329,
  0x4e31ca7878c329e361de12852ebe4598b961889a0ac324cd37c89320a91a1ceaa920e919662cc1fd669195caf9a8b3368c3256474c3818e7851279f9711663a9,
  0x2f94e634381bc563fc9c4990e448f473358a30d33b9468915e399a68f0c31a673478ee6b0ee0bcca4883bc6c2a9acc68707321c7784a4c42cde53859a9c7334e,
  0xacc3e9861f4c3518c7439d424cee14cc329c31599760615c6f29caf1667f23c63877226065d18e848932e8d64d86e3798675112919ccdb0518623c6186e3e8a6,
  0x9f45930c1f4c781a1c30e6a8792630c7d59c4c599b457a3614c7d0de3ea8e4e20ec31f50a165650ca3e86f1f4ea0ba3f8cc3e96d2315c9c0ea16424b28559849,
  0xfe3112559
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 17 (p512 [
  0x250729c3e92253b2c3e97343368659f43ea9cb945c0c29c8928a025caa4a592324a91cb4fa44887c6d7b22d4ef9438f9099295f27d11683ae483a4e8da9d46d3,
  0xa53e90329443eca5145a9c5295214ac7659ae66480c9df22ce368ef650a2a952c8b539ae0a30c6f24a809fe8c916cb414495961968d9a453996990fa379d4ee2,
  0x38a8214475488a948d03295967d0da187351667a1dc1e8de529646d4f851549237ca2465a3627cf9244da3e59746ccb4786d2a44b46e3e1b449ccf3191b25944,
  0x5c4f929c9980aa4608809273e9130712795916a77c8398e32530c14a43e0e8f63952b932c27c1bc7665a3dae9912b47d7248d96332cb968712e61e8b0511d48b,
  0x83bb1459a0eb9182a89c413283accd728d069635c9b21eb9cca022326ba068f1f29b25a809dd228b1363f9663b91631481a6ca71f5222cd321165d245126d0b3,
  0xe63966304a31c532304711dd121dcc748c0c3897219d12182992e47ca25661322eb14b9518710b68f2443fa24b22e4a33987730d5e9f2a235cb9609093050fa0,
  0x7d6621661cd58f2b16663871628b331cca224c12454a1c4b92cc59a2459a3cba18e43ae4713a9642c9324489b214896089b388c53e49b489dc4d91e14671164e,
  0x11b294c3212224a54d91f3f0b9878249fc896083fc9d1b80acc5c87f598911fe0e404712451ec71464d91e629351
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 90
    (br 139
     (br 71
      (chk 8 6 4 3 4 16 (p512 [
  0xcb49b9aea943c6c9691d29b2549c619968ccb54a49d1d4b62a0db250ff2d2a715668273442ff3750ee2732bd034650e475494252d282a4a134d24e96c567b0f,
  0x2b47697159e862c1c6d2943fa5709466268b18a68a6e6b92b27c9ba5aa11af150be9b98645a943243e93a9d6233458c25030b19f96d52cdd2d9e8d71f240cdc4,
  0x131ae167f216658614399a15a659f4a128a9931821a16cb14a30a0c9340abc2e89f1b49690a1f408e20d6a5454a758853ac45f502a4c242c60e4494b2d0a0cb5,
  0x4fe062963327286a089f2be435d94b2ec5dc9d3d4ae13150d758a7a8986b1322c69a2ed15195dcb4284d7588d661854a4c991b5764b509958a530ca5aed27187,
  0x13783933291622ed0b21624c9f4b29665a1658d067e2c6a08cb29e972984c0c155a2648225f2368f5455d8f9
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 16 (p512 [
  0x6206649321ad0e46626730d720d32ff568b09c5014248f8cb1f50e4fc0c5491f3fe2a8488381a8c408d77f93e1ad631b538cb29c658ffa1ac43148254a1e1e8b,
  0xda2ee3a7122a10dfe37aa47f95ea513f3ea4d96334a31ac2bd96359cc9eaa6819ae359468125a95c6c65a2623bfd12314328af2049f6b9fe44a8ccb1feb144d0,
  0x508d72b24e304d17f8674fa9e361ccbb2d65dd3d6319a5dbfc1cd4f1b87a4c518818393e2649f20e369ac1ad4a519fe294c93f8a5579374f9f5ae20426a5a668,
  0xca72568e94e819ba5a20e1f1b9ea7c1a54620ca3132408bba1942659f8a919651c9d3f40c54aedfe49c5b24e89a0cfe29ca340cbb4f85b10e56a0d5e1fc9f5a4,
  0xe7fa265187387a0d029908da8dae5381ad467d284a740881284ad2153243d2710c5f05d4b5aec11234b6368f98aa34181ce1eab9766b24e7fcac53a928096d4a,
  0x1843315065b062a275349ca341c2c30d4629e1e28e4e6b40a846592d329068d8a132c3895a66c0cda202ad32d5211235b1421d12628d6cb28c1ae5d1b586a123,
  0x9aff52a2489853c752d3290649cda4752d2ec4390a289cc429064260e2148791ac493a1ea5688730a77c8a32c5065db446d818871155220ca30a36198b2b14b6,
  0x295a3092050aa311b26e8dbe5a25499247cd74091d20432cc62054628cbb899f4649f295c7d4e474689974d19661c9484a066597650e1f370a36b94e43c6c28e,
  0x2122ecfa57b2c2c5823441f0da3ecf52740952830be12c5b6b90b8f8f9628539ae918a720cd1548c71b1231f273
      ]) (by decide +kernel))
     )
     (br 79
      (br 71
       (chk 8 4 2 2 5 18 (p512 [
  0xa185270c245ac46b528a54548aaca52cac3eb467b1b045b44bb588264e72d49447e367f903d5c1429e922ee828cac4c23350934c3e65a699864e2929cc0e7b0f,
  0x88b18ac7c4546ab28d1938c21426d184715d9ac1b54166a0a34d4a20e52c0d2d45466c9cd39592d425a33d050caca98286d206669766998482a071f7c8cd4662,
  0xba1f2d3408bb4c8b1c2d4a1547c81a42aed6240c2d8db094559b271f2174c213785a56a29765a1424dcfc50a960649c809030325b456692740cbb24f0724ea55,
  0x81a7ea5335152c426576283034541c67f2d5881f67ebb82c1c8394a8ca2a4b59aff0fa3685d90a61284711b4
       ]) (by decide +kernel))
       (br 158
        (chk 8 4 2 2 5 13 (p512 [
  0xf49e0a0fa8147d0920aff5285264ebd8ff5ee7e6191852b5d1f24f2314ed333292a3f37818a15449395e4150940a3ec110540a94ff4547fcb6561ccc148e1f1b,
  0xc92740cc54b502545034e50124f2d7f89bd5ea72b11522aca40d2747e0b45171334a0c1c458da69a7f2320f4914658a9606689099685dc15092e2a4c0e4f2913,
  0xa354c8ea5a8488b26e1ea526e87a5b230c535e6e7f8cd3fd365d891a3f3711ca08e253bfd170324e848d7c
        ]) (by decide +kernel))
        (chk 9 6 4 3 6 17 (p512 [
  0xb49cc1129698fe0d141926618d9170553823e8329e362d9845391b16d264185b5889366c9cbe304cd0ba41a8c688833145f24e3630e1e61083688b262c9cd681,
  0xf9688353e461948d70d4c534974948959fec535e0a6d4188b29ad7284b119b25142284688d60e24ca25d061418a26bb14fa1077f0faa3284b10a262906d13891,
  0x944994d8fe4987c9fd0624d5220dfecd938851ae628e28312d2960e7c893a3ed135e6e3154d1c52d919cc40d0662bfd47291620736bc14a10f9454c511486cd0,
  0x4d1668d6d22b4931371c5624960a344cd499f48e99a58a0e8509b2b4d16685097450a660a8330840e0e96a368aac6a659c216cebb0f940cd18e8f93465b0503e,
  0xa35d1f398837fa8c42a92849fe474ff60ac410b271cdf236b36571b1625083fd8c68bfc735d858c0c82aee7e474968bb839aeb1136a09a2cd0e28e91d5889b50,
  0x5ac54e4dca313785a0b1f43c919258fa1e1a6529f46930b4418ca59ba4e33537033985296319272d127291cfc465629b7f8c151449e6ea4b44369ff3f292a518,
  0x73031362c5519b99a519072795bfc3694dc18a36994f8a93f19aab9a73753c41a2a45536612be4e4de1e4fc28c72f94547ca64215057ca32b18f842b45032ec4,
  0x7959052c60640d2d2bdf21a62bcd3a69f49920a4ccb4ad93d144595a5091f0b14d9171d33539688bb26c8b0c1a0ac441b3606206833154647450516a2a7e30e,
  0x3447f2148308560a130322c3eaed0f12d0aa84c9c93c3da226c8395a06b115581a5a87b3431582339ae49cd784841b44d7968c181a8c1f65a23eaf34d
        ]) (by decide +kernel))
       )
      )
      (br 84
       (chk 9 4 2 2 5 19 (p512 [
  0x35659b965a2d449f866a0ea24652656bfe4e30d1d24e58a03150a220a831acd7334da49d018acfc5699a50be4336067f8f94fe0b1f1fe23cd73fd1f68a96372b,
  0x549f9a65368b2d8393f4048e82945c0dfe0acad15b4523cff1a6a2c54515469fcb63e32289a972d14d839127cd147ca261f256a930b14b01969a7373268f885d,
  0x7fa5a247618a92782a1635e0f4307e8d9371628f475a31f9f86d5455a1b4cd2b5f220a43be44386f3fd868150ca41a28b2c458a3c6f8194d0ff2347469a7ea2c,
  0xa3f1b5291b4e549918409a2cd1c4a72367fa0e368aa1b59a7d1a6536461b54b1f1ae658fa8aa0f1d818cd24c5ed6193a36d11fe5192d40d37b6aa241d1593b5c,
  0xc6595a32df31347850cfc8b202162d13f8ded72b44ddf234aa268962a71f2224ff68a6e61c4c2c66e529ae4dcf940d0e89a3e371d2fe96a7235d072932722647,
  0xb202997f93f2b2a5a1c6bb0cb132c65c4c58a02284d79fcdc938d722c7d2867eff408a5b4cbb125a5a3296ac42949ca3e80cfe5a32df3370862ed0e58a6e96bf,
  0x3c9baa68987d50a0483a02449f3451612862a80bfe7f2d27280901285f20d2d13e4a114a7cac4ca21c692c452a33030d11a67280a0a58cfc404b128d4a4495a8,
  0x829428114a99929b4584a12c69a56c641456221c28e6e82a370b2c54a41cd21fd0f151368812c4fa80a9cad0d328ea6a17c8f957c415a256942b08f9589076ba,
  0x1f252a264a5744954265be4cd20e29df2b18a9f44c9f21f4991423e49939a1c7cc4e4aad2460f99bc9d0f48e9a6685294e7ca04a18a8cd10347a94693e432d4a,
  0x1652c4cb2667e7cc5505107a48512a34d4167e23da2345132519a48d2724f5d3360a41cf943ca9a36116b132df250aa34d11ecd
       ]) (by decide +kernel))
       (br 149
        (chk 9 5 3 3 5 17 (p512 [
  0x693a7a9df227ea2a7b050f9a6a5a9e86954da25cd16a31a26b90120d514d91e4cb343e48123ca1419a240cd1afac63f1b0c280896c05297c8a119e6322e26ad,
  0x3d5260a5254b9393d7fa271d23a6b9ff531514264e7fac5a25bd47294a8d2c49946c51624194689a844787d578cd3686f5bd2d23da29b1623f83791e5faf82f9,
  0xb390a126d182d0e7e29493265a60c61f481519264cb3440d9e83a273d848b6a3a8399a811b469be62b2914266851c74c3132cd182b1408c114e4dbfd01458a51,
  0x14ea32c4106ad9763b3f23e2949b0fa41936a32c632297414fe3a8b81a5aff19e528cd23ea36894b5156232f4b51549a08a74987d61462d249b97c8591693292,
  0x44168292c9c9388b81c559a1756504d6890261c14c99e92548c1c4c182b465a24c92cfcd32168fa33270f9589831524a414f968cb69b4528258a3e136619b481,
  0x39a68f2962054669a85557ccb48f8830c737146819388aa05a63352d45462c9e9647492a3b4913d92c2449d9e8f91e2951d809278492789cb5a3531394960649,
  0x55727aa313d2eac6067c9414f4858d140e833f1f3516689330434e82a8a17254669a5042ea8cb12d2a4be63b2710b4ed4693927a6885a03498e90b69816d4b9,
  0xcd0d34fe4ad111e9293955ebe48e7e4e43351e519432583c0c4060a416825
        ]) (by decide +kernel))
        (br 64
         (chk 9 4 2 2 4 18 (p512 [
  0x322a21d1345a3693a9c1ad1b8e830ccf8fa0f5b2e88d87a8ad6cfaa17c85b0b67d22c891fe8f87d17516a724e22e0e538a722ca18f90b22cde174a17fa0e06a3,
  0xac8191393c6c20c8fbfc2d429314520e9fca4d60ae20c7e3648d1b10b3e9426b29e1229c698de6b1ae5b29689c2e4e252270c21ecfc8b1bd0622c91a24458de8,
  0x544d1b49df24147fc6e061a72743d030c645a071b8e90722c0d61e20ca793be422d4e83907035882f20c5fe4ec519b034c9275788aa3d074fc81d2c9e8e6879,
  0xa46cb284da414cd324ba284cb17445997058e905114218c29ea0a2f9750633487a3c2ea0c82a26a10c29391f49e82c520230cd3509971d7ca641ae4e8d92321f,
  0xb2bd0341ac4316063464e67c14b643d1b4fc368a61b44e41e7ef90e69f8db03206c31aea5b4e1621ca5be459125139f231a0cc335a84828cf4790a4488f08992,
  0xe51d7c9f43e867d0c7d29d0634cc23444107665906b8a3c8b829b606a5162a59a2898d130cd39e8d32be4e1a287a0c699873d15f271583d0de339a24190c7f11,
  0x741ec951216c368b60f48f39116449cc3591e44c9d061f52d0fa478b11a90f34d4e65d4c32c7a44cda3e9844194f277c83e4cb9fa368f2242d8e62c487a39494,
  0x2c659a227b035243fe0696c760a8991b08f368fb0544c81a4e8dc75f28911d42da61b413cd6349627d4588b08b6bc2c4e46b699171d216459fd1e4e4690f445c,
  0x7f0f98d996d30d68321219c83878731f491a0e9b8fe87a3e8727b05818cb21eb1415137c91f344f91f3150ff818fb3d8da
         ]) (by decide +kernel))
         (br 71
          (chk 9 4 2 2 5 19 (p512 [
  0x6a0b1b04ccb5630f2128790743c513fa8b137c90b335051159f8b18390587c9458c64415af1b1326660a0c638a6ca758c7c528e232c8ca9c9b2656280c76068b,
  0x1219af9224a523aa7d2e4e6ae1f371f296a7a669623fd371f8db44528892963e34cbb8590b26e12217052c6360e642a949b8791f33c3eac45db3483c248fc546,
  0x1d4249f93d4754a53c947c962528e69b196838a7284a520ca6106a5284ff2d8783997482a5aa70bb42e0ad310e35962529fe9b8f83b16714b1d8287f58b5c529,
  0x941949f469ab25da0a1425d58cb6162c49d9aeb1936284d32ec9326ccb41e533f272ff0932e89b3e8e234d4b271362c54241d2752cb481a263a163509894e54b,
  0xd264ad13256cfcc244d040ba615d99e46d857f94ea1819b4b699a2c3652967a3e4b1968cf07cd2ea6b0c9c295678296266c1e4a4a44f1647124e948a5439b49c,
  0x40ca995396c3c5087316d034dd3653c9c939279bc6c5095a5387340c5b4d8d71f0fe4b4a72bcc526cc22ec5794c7f2125c47f9f94f0550aa220a9905
          ]) (by decide +kernel))
          (br 141
           (chk 8 4 2 2 6 15 (p512 [
  0x89fe7f1bdae0b30126e9eb063e4dd622967f16252c7c418a724e9691bfda253496d4c9ca8c3298a68cdcad26e3fa9df244c96d4c4289e9054a183134db461e8b,
  0xa50be9b52da32727b0f9b96b4944d94256892c14cd36be4414d64f4fe55d36d18f93749c66a3a652b46087d334ca6d10526d9a5667a3fe3a09d26d189cfc3043,
  0xa514a43cff4d94e51c75123e47f8ae1f50aa11f23e5425384d1f54a893f8c1226ff53d26d10a52849b0a54495b53d2550936d12bdae1628eb44194d3368a135c,
  0x63e3fa1ccd819b440d0b3e5421b458cf42731f7ca7a52a8c859f2349fe9b4291f1bc47d0fab8b17fa6c4d8d753d063e626a13e84d94e51be451a3e1e92d4f4fa,
  0x7f9bd7caf2269bc3c968a14067228f259bc7c4990521d36628570fa56c4d4222661a6cc5a88a113d6bbfd5f29a9ec7c6088cb0
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 18 (p512 [
  0xfc31eb41b46393a0e5b39889a2b1d1b4318da7d32be44993616c2db3e1269c0c4b5077cb0c174a32c5f21b5a23450b41c6d328d114d4e5a31d41d157fcfd4329,
  0x623e9365b30c7c962544b185a32898b126c9993a2a296b6b46066508b26c8f96c2c49b8e90a34c9da261bfd4a424b1a0e34c6552d4c318418fb711fcb62bd4f1,
  0x98a8368a8c688d1455163e50584a6c4267a1a2b119f05819935151d7ca9d0a1c4cd3e55a1c4b10c4585366b9b4a198aaaac21064d58be5321f49394fb3a3ed11,
  0x51ca21a4da10591945a20ce4f24b1f7c834962d1184733fd460e6329fed120e40dfe9b11368a8d26314cb57905474b114606a8a93be54e21241b442127d0d22e,
  0xa5aff13247d49164e623f15165fe23f232260a4b46314e4b4a7938a72465da7281a2707459cdf22c52529c8299a59466be51247c49936b13e9cc2c64eff68d14,
  0xe9c50e2659a0b15066f19454589af1d23a4da2b4326e6b95a465434dc7d16052a1cb18ec9c26c8922e3e898b10baa12263b41141174a582c04184ca89a9b3968,
  0x7ea50418e6731d04d9630f28eb241ca132e9666be65a1f53d334a525a9cb449291f41e5a89a1ef9051ce452c3da31d45994658a541926539361054d94ec11448,
  0x509122867f1d87a061279cb131d40cfa1f293b4481a0e878d666c9519368d34641a2d38ea068cc3c80a7a89a0640cf96991960c9c4051d43df33f31842d13a9a,
  0x26e1ed1066a6cae2194648c2d99685a3249541466be91c24fe8785886f85b063e2170f69c0c1061e3784130cd37c9534f6061a30f34c4dc0e3e8b16252cb18e8,
  0x11d14a8733469d9c2d9968798c6ba0e918424933059f6714a53abf532274f2fe69c7e4e47452909c991f2d913afd4e5a2eccb0a547d0e5088353
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
    (br 140
     (br 81
      (chk 8 4 3 2 5 14 (p512 [
  0xf089a88c545a14c17ea5a31c84a14b11663a9527d166428868150864a44a586564a242e516938b984a1422d821425f639f48f98e814187fa44b910258b054b17,
  0x9462a0a7d4585cb4d050a134d02890b19599315548b90c52e5163ea0c9ab4d3e2376b6bd2314f5b57c8088b5c90394a36214c53250553cac82cd5671f18a224f,
  0x295fa8ecddae14afd10cd30863f45d44a2dfe1a76f24c528871d3f47ec264e083808c2a5314b12ba54a84fa85186284fa2250a52858982619f4a540844b1482a,
  0x1fe93a0d4b0320a3a85ca0d0552aa44147fa4a84a94629f50620c7d69a7c6094a26c9f07d67912378fe4153e83112c912967982a193acc325125284fcad3514a,
  0x8120ac52943e89ba4e7d509931308a4086962a0c938c3225fe639162aa33d0263a8422d27678be833e89b
      ]) (by decide +kernel))
      (br 139
       (chk 8 3 2 2 5 14 (p512 [
  0x3304b62ccfe639279695e2aea5b1c95abc57ad3090c7a5a6e5dcb4a0c9c59c8e2611e41b0c94902067425034f27d0ab315a18e8522cc4bb24e579765cc8d62a1,
  0x5b23206939669594ec118615ec3528af918a760a2c2cc8a4f98e548a9338a7608c743d1685588c52b4608a59392c2258e6b1530b0b93155e8b89a0c4494a6092,
  0x42acd6289a3c15eca9953998e7d2b459a3c65588af23e269315a2be463e9662bd031cca95290b2bd824246709163ab4228a661972a5206548ad4b707311723e9,
  0xcab30b35895a3698a89a9c3f54e0ca63acc732ec91967133e87f21d0a9118e1771330d4e8916615a45952
       ]) (by decide +kernel))
       (br 88
        (chk 8 5 3 2 5 17 (p512 [
  0xa25a989670f19e98cdc5dc9eba29419d3647aec5d8833991b2ee467f819312941f4a5165294187d499fcae9864fabe561865d2b443d8f5d21231d0361a050aa1,
  0x8da447127d8e7f175818ff6391f59a2d5a166450faa9152c70a754a3c31c8a54a4c8498e60a7c81865967492a61e638c131d3e295fe8b42a0c30d0220cb33e95,
  0x916393e22c618374f48d5225b0f49c59952304a98d95f2b1820ce815254e43d279292784c0d4a1c4494959f51b6391b81a441928d8c4455993e0c3490cb84a4a,
  0x9188b23cbab331c93a9e91aa449a062cc57059309f4714588b63ab454922114fd2b5260faa91969345a149392711f0f24e9221e8f9fe8b21c8f1829b18293818,
  0x8b21e8f9023b90f47d4e49b04cf212609165269e5252b
        ]) (by decide +kernel))
        (chk 9 4 3 2 4 16 (p512 [
  0x924ea11861fac329d4210c67105061fec945a14918c723b0f599127d26a7fa962620414487539b44764e45986a512529e0622493acc1b592a7a68c7ae9f60aa9,
  0xdec106181a6a30cb34d4822ccba63a841ccc7608c331d428342a7c5099220d4e4592743c8b08e6d224fa4c5150d236b2420a3aa142853dae47b4d4a0b380aa2c,
  0x77a7c6d091831851f81a5727a69438e9b41e927369668e87f81a0d4a202a5244a1102629224182baed430331c48accfa5448110220461209123e9bc448892cc,
  0xa48a944794aad4191d4ed1b1868ecd5431387acc448912264e8483f9b51d17684c8c8950891a848ea2506122b8d748f8a7939431d18e4d5a6a188f31d421ff5d,
  0xc40cc7a085a14ec5b28c564c1482a9243889c95053054163d2e4e40d435454549c8190a225235084c94a3693b263e29c608fea120c4091b4b5162b66a6391d26,
  0x38e6a589884a0c8b06d9b85cc9e3a50986a50c34185c9974d3fd1d49d4a8512751d37186a5509f60ac714e52a56a988346cc7236528fa67c168e899292527f31,
  0xb4810ba20c9b369028508a57541474da409f543050855098a5688b2bd96494c51427d418114fa9a93556a848b24c67a4e39a2a2858a42a046492269085479764,
  0x9528fa831925288540a841f46d62a82448ff428855c91f14e8f8fa92c74c315d1dcda8e8fa6f11f315226093747e16835288731491b24834d83997485a12629,
  0x8f33cff07156b250f10f29d
        ]) (by decide +kernel))
       )
      )
     )
     (br 81
      (br 105
       (chk 8 3 2 1 5 18 (p512 [
  0xe58e33d0254a850622a37a048b46ca9539f43f532349024f9075489f107409527fc74205a3053e854cd49b90541d12d11052a4d641ae42f86b5c8fa41cad4b1f,
  0x5a8488183c8c46e02849370de81838d746d373bc9da209b9ad0b4ad2349d09839ae8dbe4549d41ae0e6ba05420bd0b2173705f8ea13071fc9b9f2409524fb5c3,
  0x26c6d15205376b97241d090d6379ae4fc9c27e365cb04ff2446887a5c9fa8124e3fd156b9fb3141a94a8813c3f9f9ad522058226f0735c4cbf44151d295af1b2,
  0x2663a2e95b1aef92a54315172508d19e89a4fc245c8d12e67a4963a2a4689733d0d66bc15065c4cf3fc3d50854932989bccf53c9c4c9312258e679fe4fbf4968,
  0x3449f10531c9f9ea24f91322a541
       ]) (by decide +kernel))
       (br 65
        (chk 9 4 3 2 4 19 (p512 [
  0x8eb1488cd4ca045983fa64b16898a344f92c4852ca94185624298a2154a2c4c5296062c4ea8b23e3f9426894a53aa47c86a1cd32548c52054a315fe59a7e0a7d,
  0x7a9ba06c70ded14087f0732fa0e678ca4511b32accff10940cba3a8875898a48b1c23e85a1d626290a5909b1c47319d9e5986a2cd5b1a2d70e6338b703508669,
  0x7fa7c9a1278ea64b9172890f94c972c14046b966912e937137968cf2784a94548379acaf33c33c7521d6252d1b7ccdd8e1cc922a5fe0551ebe494c0c678b13e4,
  0x49f1a27cd66370317258837b5eacb351d176068b2a60a4a51b164b31032ea84b91330584a141646526e94cb5a2124812968d90a0ca3997e4ed114b8ec0c39916,
  0xeb3166a98d866a64712c5161fa8b4d87523a1e9ae4dd238d8b3219742e8899b91d2c646fd508a0a3b3f1fe63aa30116648d628e98e4f91d565f31b07611d2322,
  0x94bac90cd47cd72e87a1748b0f49f47e6e5c9ff05449031668199b0510963a46a11826494241612891121150b50c5ceac50892e89a6682e994ff2182f8fe8b8d,
  0x382aa450128481861103328c260c760a4d335322022cc8b829422ccee1cd293fd3e992e8404a12ea65f2134d20a12e99af9324910c97cc54e21742ebe4438ff1,
  0x12152491035c96267c95021d4a92e4e2103928e2b9212753e4c9448b3224ba204b11bcff0d7679a2309fe379752241cf90bad10ea9b2922ea827fa2533051224,
  0x2a454a6459424773e44063e8d8a93e62a8b08d9952235c40a36548b232c7c7f4588b3786544a12b31621bd0717e069b162a0a
        ]) (by decide +kernel))
        (br 55
         (chk 9 4 2 1 4 16 (p512 [
  0xa73034d922a51377c99eb294b839130ae7c93689acd039390341c59c9d3e4acc4d04f93147c8e6476365c8eac11f240935626528d9fa8ec0c54902599fd4323,
  0x2cb210f0b3e4ca1653e22c9f0858e8ea2e916b91027d3145998a993591b10a3d40cc12f84599459a0445a3f1b4244393e42c9c599a3033b80887a3e91c959cc4,
  0x61aca93f8c71ccbb2a4450f94c88a3ab044c9fc81968872142e90e4dc0c3a9fc3e49f39903514ca33502990a1679a25d94e62a44639027c99aa9829f4639022,
  0x491318a12297c629c4a689a6698b070b3315fa668992e9dd925c87cc7c59903509222523e33ca12ce4f01166a90d13e52b809530782a147e8f9608ea264813e6,
  0x9030311f45acc59892accd154883a6d323f89b2e5230518264860a526399473508ea32482ca5165c8c91923d335220d6993fb143f8112e9fa204a1132509ac26,
  0x13245
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 20 (p512 [
  0xa6462a4ea7d3f821b0cd11a264a6e3f1a27f3fc12b3c1368944c76618c326cd7578af3e5151f23e6523d247030b633c2d9e0d6c70a767a6f0306b177f9f502a1,
  0x527fc8c1ac5dc7ceaa93e91b1d49915229e0a46c65918a71ea146892332464cf5132c50afd4b48d8734c8588ecbb264c62c43b92454bfc7c8414c9cc3e2ccf92,
  0xcbf5b6380731db45ae3b98f3793a1247c99166d72be361f3370ca59cfcc733e062969b97d130ca5065a4250af9948c77fc1417e4e7e85f398bb2be3626e89b46,
  0xd3227aa5d6ca77cca4ff10e5d8ea44cd717649c1cca2623924907226991d69e1ac308c131e4e656787ea269924e8d8e6f903ad6cbf038f9ff370737c82ec7521,
  0xf0a72f8897f91768954ee0aa21cd55d3a818caa5f399742c9122195240421a266e164d12c48f90e46fd1ae679fb094288727e93966f91d42be3e8b913a7c6c44,
  0xfcdc1cda263c4d124887311f8e8af39be4c7438550f4fd03d228c2c73a91b11b7c8eb051f22ccaa21953231177ca4e918f418e45344aa219862cd722cc5f1661,
  0x2d35488fd122988fd32c6c7c9ccff6285998cc705d489864c99a550b38d9fe4318a808e28b42a244883ba4566389f245a9c1d8997f89b35cff31c1de7e1ce3e7,
  0x227cb1423a3e1668a1ad0b2731f8d88f98a4296c92a126290b239489188e5742c45a0e2f9331f10b46d668a9fe60bf6060ca48a04857ca6c5c5311de060ca3aa,
  0x6508258a262ca04217171491d59e8b18cca0b65f47cee910654585683a1c678fe638be2166b8d8812469a98440a2cca2ca1421d668189910e3bacc3ba2d
         ]) (by decide +kernel))
        )
       )
      )
      (br 80
       (br 62
        (br 64
         (chk 7 3 1 1 5 13 (p512 [
  0xb34c4550541cb683639ae1135b15b35cc70bb2946d628334c82a6df20f4730ba1167a939273a9ae838babc0d7274183b24e6716d0e106299046b0ce87899a6a9,
  0x13e9305f35a0c4fa1224e2624e0a20c826d1a618c5
         ]) (by decide +kernel))
         (br 84
          (chk 6 3 2 2 5 11 (p512 [
  0x64896834a4214f9229b48914e41d271046b6498c9f11275166618c33181f0a66f648833ac4c25ab320c43d05599d4c9639fe87
          ]) (by decide +kernel))
          (br 148
           (chk 7 5 3 3 5 11 (p512 [
  0xd4f60642d4b939092731d82a4633c6510e59b1c2ea465a15cc721c9b57be454e5a3448b99f2d3fcf94558e4ad1f3e63626d170cf7ca2ead4b47593891be55f13,
  0xa527c529937109fc27321ac990b4418e8c796c1446eea9e884ac44264f3d2731d9b93d1399eaec919190b21c156824895bc986d61cfc9e90f1796b4421ca
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 17 (p512 [
  0x545c154c1a5c9c3f92236cb41fccf418df2b598c320c489823faccb894a1fcc720a3fe65666d07754e3a93be48ea5a0bdcfdfe48a5a9bc767254e127cb463713,
  0xf45060b272ea58a72529394766f2d0739ec25a209bafa3e730d70f0c158e9649616c72bdf223a92b1d233fc162a8d2cbb63cb496c9e2e1ac9341482a1e368ff2,
  0x2ccbe809949b8b33f9244d98eff338f957a1c21645438451b5763987f1ac2ba168e9b52610a8ea2aae856450a26d4194109b21e724f66e638c741c742663a58b,
  0x8428b465288499963a2154a41109332836395b4287ca94c91449f264fe6b36c143591b618f9345a63250f638688f98d99449bfc2085635b1cfe21e41acc639a2,
  0x72cc829115b1fd664fa149691d1ad2bb8a1252ca63e51d424fe122b38d9374ae06836385da6c651fc26cbb9b8bb92c6c4b66eff1367107630a0c24cca2a84564,
  0x38bdb45061ae7720cd1499fe060be41b452b40c9597568a5aff18656d1d4b5a21067f40df31b4f8d10ca851a23467a3ba45662cd071f2732ec498be338de3990,
  0x57aa7597c89320e632d8dac4969095042ec7f4997e6e43d1b1cd06083689cc538e70f0688e6833fc6df20ce77136236d11cd068519e0e65d24c9b688333ba445,
  0x2d0c342cc47eaa219e62d17f81db1d5e0553f937370aac729c599a2853287f2bd151314766ed10c95691f818ad92a1e8a9378ebe47c9a26b95e5dc8c598af31c,
  0x2958e31d865dc5c2958e2ecfe9f0c73fd06d11a227cd1878852ee4e1fc9f8182eacc9f0e63f966930b627cd60c4673990a8326e3452645d152147341cad8e18f,
  0x7f1cc324734990a32493be4fe14f87915a5be506c714aff1061b5671b1f20ce84be51d
           ]) (by decide +kernel))
          )
         )
        )
        (br 86
         (chk 8 3 2 2 5 15 (p512 [
  0x72450f1fd664b5fe24f513e4938c9a8c95524b49aa0c3ba6ef925ab3176a19372bdf21fd668bc9c7ca4aa9949514a4879669921e31eb63fa5b2519230aa63713,
  0x986f25a7f22e91215665651f2c443d2d63acc7c98a938d9368726a8ea1e969710ba532e2b11631d418c910941b1c45489244a64c90926e1e424de8f7c8852948,
  0x2ec3f881aec4798e7fae9d4206398c29320cee4f98e710e22367fc5d0922a144ed8e578a91328ba0684cdc4895307a59621fca94
         ]) (by decide +kernel))
         (br 88
          (chk 7 5 2 2 4 13 (p512 [
  0x7cc943d061553747646f914e878878d6a723d86812e82ce83314948494e8e90f61a05fa0822f8868490f48cc98da0c8d9ae1ea9c9f0eebb26227ca71ed348a85,
  0x2b24a43fcb69a3d0409cd86fd0c7399065d2ec46e1e9b89bb0c7a91823d871ce1ec34088fc0d2714b1b2372319e8780eca52591cf4478c746e1e29e6e40cc71
          ]) (by decide +kernel))
          (br 67
           (chk 8 4 2 1 4 13 (p512 [
  0x28b991acca5a3e858b60c72e8e70b81853b4e2a2633744d050ac5b8db0e3a0be4caccd32e48f0fe69a9d370b3455873d11d2656639c4dfa3e43d21e81bf53685,
  0x17077c90b3e4c5b0cb3a588da4a83b0e0a6288aa9647b4c5b0d629da6452628aa1247cb6c308aa0499415871b9e8f931c81952a71f29912545d8e3fa360ce5d8,
  0x7eb4e3a34cc12bcc710f63acc8e9fa41da67f1a2408816998e73858399ac3993d699661ac8ba4b1b1ec74304d64188fc6c6b31cb5f219536a520eba9375d50f2,
  0x2e863478ca3fbe4478ee11444be50541b1c236c7579221f233a163b8f52635987170de22ec3578fe8122e598c12bcba1a27319c812bc8d8fd3facc4ed3d68902,
  0x1cc652447f099
           ]) (by decide +kernel))
           (br 137
            (chk 8 4 3 2 5 17 (p512 [
  0xf22e3d1823387ca946f1d50642d1d2465f599b4fe2948118e91d6c1f8be80a2e5d8675488323d8e6b192528836890243cc7599744196620440c750b359fdfa85,
  0x569fb4484c5c3998ef91274d66e6393f1a28b99d091e83998f372e50960d74da26e4d91e30c6f638c72e56619d530f0c79f854cfd35297513e61e4066f1b8e90,
  0x61abd020de48b1c21f1d42cf9368ea830c6419278288291a1e1066b414f98daccfea52768d882a527ca0c6f638f95d868a0cf9399173e51e1251bd0647b1c31e,
  0x63a043a9f24c837be4991d50631cd1499fc23c915d95e3e58e31e5a40c5c31d761ace6092732bd06106399771d2cf0b14e59906f94890b28e85b1c914788f22e,
  0x1ad767c95e9b0d13995e24e96a6e7f97c949f3091bd8e831127c98e18f0f18eff3387fa36d129cc736a4c398a264a441b535a0831cc73d18f1d7ca3c1ac93
            ]) (by decide +kernel))
            (chk 9 7 4 4 5 18 (p512 [
  0x5b8184e46ccec720646c7743d0331cffa58c3649cd065d024937271ad0f399020d73d8d927948d143c8f50c87b0c27c8f19e06879031dc9f43ce6832ec250b05,
  0x6bb0d1e41c81a3c9911e4acff8da1ec32cd3e17f39a7c27cf9399dc94c0c43cde2f896358f94e50f3987733b0c87acd4e1a236933031722b99c8da1e1d4cf07c,
  0x66fa5883239446391446f328ea527513e81208ff31c6710c31d8233c9c345831b0d129d0b529024c9fcd66d1865ca022f83784b2fc0d0112b27f250965f2e606,
  0x7fa16bf95e832ecda7f528929fe538664518e8113659892a4e9f40c8f2cc7f2f8b326c8f1d89b388a523b29125060b75919c3f8924b1fe26b5150529218a098,
  0x541909499b4fe2bc2bc6d4ad8e4da3c3995e15193895c9e967319c36abcba830308932d2ea245d8c220c8f1d4b32083e54e731d5092cc42d09689667ca0cba91,
  0x51b43e7b090ee4790220cbb2ea9cda1cc06ec114cbb39841b04bb339748793d8d863c24530bea7939b4d64ac479224099224c7532481359b65a11e144c91bc7,
  0x5e830e6930ce5788a8915e81041b050f424e620c813388f31c8157d74a0dd4ba5952911e578e24d906c30930cc26e6e41d35610c1419366f93d0461e8287a463,
  0x148d6623cff4186d0d11ec74ff698817e8b334499085344c61b4bb47be421262b24993687b410455f28569a04be3e47ca644ca7c1650a81399fc408f9182339,
  0x98e40d6e2e2b66399226ca740c3c8e9831b5986087aa1c1d1f45c49d8e60c550918e478ca40c3df231cd346d0f0c769895a1ec315cce80a2f717ea147c98e29d,
  0x4d444982d118e918c79bbe4c9106810b89b51e44863a7d7614e9f3e582a508a9065d1dd86928929030f425a219c5514e418f487
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 55
        (br 77
         (chk 8 7 4 4 6 14 (p512 [
  0x763889e6766c0c9191217da228267819d523050e6579722bcfa1cd4a27cf90f43448b5c9f23e88b4c91b43c7348c1448b2439a3e23e8b82a1e33c0d9a40d0e83,
  0xc216c7435d03529b4528cd819825ca8a894585159a990cd4c8b93166a1f6569f578289b51d067c28cacd040b25f21b4c52eccf225a27d0c9314d73ea3a8788b0,
  0x272464fc7d321948f448992e421c77368ce5ca958223c7d10f4493c43d728191e3e94120532cd05c92d1454b2740d02c13986b885a64c2a511f41d32cd099314,
  0x1cc712242826566a4466a2687982b315a18c8b399763e48b205230313256982870689b49194a1b627
         ]) (by decide +kernel))
         (br 71
          (chk 9 4 2 2 6 18 (p512 [
  0x19a629cc5276832e60a9129852aa45494a8510552a2a83e1c42592699a45d94cd632c12e3665d1c4c94e4fe0abb0a92958e838c67389863993132c28ec0d170f,
  0x120ed2229d4752e1c2c727494a79b9664dd968ec0e0a0e683324c3192619071f17631902548bb34a06a7236b30b707438c7176cd1a62d976a90b62ec867310b4,
  0xb32b4a93e46945853aeccb196c7204b318e5999629d76a91528b82c4c17636408a4acd924ca06294c91c4892e452a446498a34d125d13e40b3441d72628d31cd,
  0x912529f553051325686bc14c92b5160688f5a64590634a94ad112c945d0a4b4c92b4cd0d35285566c15526b2162a48520d5a619222a4a75d88aa0ea918cc7398,
  0x63eb4c4b0892e4e685112bb538368fad30a56ba8a8b23693a0e9fb3424b0329d458faed323e4b3224244899285aa514a8516665868c0d0a2cccb669b46994e5d,
  0x5c050a2149ba3f034584347cd712d68903459070b23e4590662c752211f6998e85314b923e9101f6ba8a5ca2c3088b35cc54890a5c9cc3146d3e45148aed3e25,
  0x10ae1668b1cccaa922e992ec2a5766395a2a4b61cca712c5b2ee362ed32871ae1ae65a947d2d976d30d1958cb32830b44b93988920440881226b3031a6d71f49,
  0x1850
          ]) (by decide +kernel))
          (br 79
           (chk 8 3 2 1 4 17 (p512 [
  0xb9cc65976770a98e9c4890d73988e63a0c2ece611d067d1964c982b342c1440881419966391220d292fe730ee658e245a04c7428549ccc72943998e41a04fad3,
  0xb941abcbb448c5264811416694a264ba36a0c46d4540972891025c9c516294771128b488bb46caf2046697673039abd02a51028914ea90da7714e913e86189a6,
  0x7f0f91ad8e399728db342c97220c7332cc7083578cd39ae50209a7f20450481418eecd1b5321ac0686d52a0c712655218a65982548d641a04b90
           ]) (by decide +kernel))
           (br 69
            (chk 8 3 2 2 4 16 (p512 [
  0xf244419670504626a51a24287c92d0fd66cd64a466982ccb98fb360aa91524493214ad731452b1ca9828838fec587abc1b51b15c5993238a2643aa4c7649a6ad,
  0x1c73112cd36c143465240b4c8a88931cb96990e07368a0d1f0ca419727704092232a568fb4636d702f2ecd6419667f15d236309b4ca20ce633c6140c0e0a3447,
  0x113314750892cdfa21c5742d0a2259ac948c269020c57c9131f41d9a3e4a0902cd42929134812163a2
            ]) (by decide +kernel))
            (chk 9 4 3 2 5 17 (p512 [
  0x8281418d15046bc6e3b0315e1a31b1d5296990677149398b63b8631de522bea75d9094b5966d0fa14e9bc3c83a4f2968a02a90b62bad12a4c18185b87ace0a99,
  0xcb5298b2b4fc20d4a628913e92766a042ee7e95929204cd1765f58e4e4fe1e42c85a0ca702a9fcfb1d8db4469a1e1a27346c66a04fe35ccb4389386531b44489,
  0x8327a2a489a6e66b4454ab47741992325671b878af46c871ac3ab343f86b8facb16c428ca3e9ad0ed319685835a0e8732da66691f2cccb1ad1b41c3d0249d1b0,
  0xd76314f935c8f98a6d1ae5d41a960a9110e39945594cd15a65c2d52598cd2cd031530b8d880b44989ae358d78d86d2a48d9dd0a35cfa8769887196a90548ece6,
  0x43e53b5398b130facd6493135c31df28ecf453a0e1199652a15a63148e9a246c8d9ae6d474b9428f92ecc53ea9c13c89538f9344b921ccd8f8b2a911d5387ca9,
  0xccd78d8a71a665966f90da5263b0b1f50a0e6d12e5521f46b84c638c743d0b33d0260d2c5d9966181c150ea514a7ca0e46e7a46c7d898a96690b334cb408cb21,
  0xd140eb667a4e6582dd3dae29cd74189ea17292e60ed326e688cb63966344c11675126ef917263c2e1e3e468ca4b931c3face4e32cbb083abaa2609a70b848a72,
  0x1cc908164a262060a7d04b1ae26988849fcf931da613c7749cbb1099ea162ec0c49c7f47c776890f1045d2154e10285a3e7f2bdaf1b07a54ae60a1f2af2a446c,
  0xb35c9f228c14ad2
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 150
         (br 86
          (chk 7 4 2 1 4 15 (p512 [
  0x88e29491f3fd6243cfc4054fa990eb491f4dc753fd631b14958b1c21d630f458935855121c8f31c9b0dab32a245cb3669522a54b48e8a298b32a62a8b89b24d3,
  0xc626c711729e365666e0ff373b8513689308f58a027d21c895984988eaf1fc7cc8c4c926879ccbb9357ca1d521f4a91b43995e548da836388948c873e480a622,
  0x3e49f45c9aa2e45bfc66a3c2c5314959b1b1096689122d622
          ]) (by decide +kernel))
          (br 82
           (chk 8 3 2 2 4 14 (p512 [
  0x4a367fb5c85a3642d9631ccb35a3c4163a05e414ff935e48f7ca9d0e197054a5232525754b3e4c782b0c5391e7fa3621ef93fcd75314e6b881479063ea7e7ad3,
  0x164195ed70408ba65689fd1e11f68c6ccb448479498d932d12b6b8a04fa08f4f8d71b10747a3f2923f2b53884a4a48b1c8b0e65485d1fd121030720d053eb449,
  0x8b5989cc3c68c9ca5c6c9396240923297c8d7578c110239abc3e4c51dd021e91d3e344b30fe299866d17f25a4e7d54c1446cff6b996344cb3588312b65987711,
  0x898adbe52745e7b370cb15e3d1a4344fa7f589434ee7a316268f1629a952ff152608d12a6263050e4e67b1b13f4ac94c74b19391612b93d2e36094c9e967f19c,
  0x30435c4c4d9a254ac4b095944e927cc54579f33d15245cf90ca40aa527588a9
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 19 (p512 [
  0x4ef90b218c994890280accd1071a8922689b60a7d54a0c0d73d0671fd0e1fd1d82b449f4c836b44a72bc9f488bb1f2331ac49df2a2a9cd111e538a744a1d52d3,
  0x328f1162ab243460aa6a6a619f2345330f0b241d3292b5c11f391632359887368b121df223d076595953491ab24c9fab1356638b159be4a7878a71011a90f49d,
  0xada05f29b13ed75898aaf0af24ccf2cc9299e599230532562c715e0ff27186362449926ce6638991f23158f15136612a663c9e1ec13e8ff24e9fd0cb347c329,
  0x346d3e599fc3345138a2e0ab109345d6266892ac4717c8b133466b44659a25989958be5178788b43c66c6c49d926299ab312743cb34cb460a9120a43cff1949f,
  0xe3995e588cb26c7f09b589ce1e9f6684fc3c750f933da246e2e33449da34b829927f1164d92633c8d916b3116669322d88b26ea68dbe44599717878265a21a27,
  0x49ac87a1c4f9166090f43bf532264639364c87a870ea26c9f36c151220493a36479275151b7c8488fe47b461e64a6458abc2a9a2154f92be1e64a6c315168d98,
  0x23257398d85b948631a43547acc30e0a30d0e359b453a366b966414b1205222c57d4790ef93eaa42c87d0fa8f24d5244b1c959363695e204a7438611271860a6,
  0x48cb358d743e4fe458e6a5c6c59c9cbb14143b154e182535f2409662cd1e7d08a8998a4399a911f285a25261145993475182489667d33533170593a8a723c879,
  0x3366a47c539fe571b3422e937091b05254d9268113629c3749c6c8f21e19b496550228b05334408d51e20aa72cd4b33636912a266a24faf910e35d133e86b149,
  0x93d24fa66c3c7f19e4ca4f45058a9cfe1744f454cd52d168f04dac67e539332929e3149ea27393361e1fe4e24499
           ]) (by decide +kernel))
          )
         )
         (br 145
          (br 77
           (chk 7 3 1 1 4 12 (p512 [
  0x2be56246c4fa36459cc47e068d86793b343288b244cf3e88b52ac4245f295abe0a2c423ab6d120b3510358bfd1b87857c9d0f24e2c4cd87b46261730346d0e83,
  0x11f23f033e5272bc819cc35c40c7e0639cdc15ca0c7e07291623048922cfa56bfc43c8bb29627c8b39390935e6e4967b1b11640d2746d224c8ff0afb
           ]) (by decide +kernel))
           (chk 9 4 3 2 5 18 (p512 [
  0xc5a2a794e8bbfc3f89929506b39a634e9f3f152af0852945b1fe53a9e832ce0a9f6b96f5ad4f2a4d127c648d153e7a58a9c34d359fb5c6b95a7c99a9ec5e6f1b,
  0xada622e344874f6629dc3c7cb247cb4c27da664a2f27a7815fa4cc53f31298cf4f9a7c3cb49f22634f878414fe8b9f253a934f9390f22e9aa9c999eb256645c2,
  0x94588511d2c516a72bc8eaa422d62ad0d18e88b2a4c1a4a12a51523995e2c4ad415169f8786b41436aa440ca9438d2a52b5a6b908bbfc8787858bfd0f3e5921,
  0x18a93cf41aecd4888b19a49d173ea4d621654919a99a08572c55ac919656b4e7e4253d08b2a4fa62b24d328269ab55f29212305091224394a672567381909579,
  0xd5b45084ac4f927d3d818b30ad668af41414958ff455fab12571f0cd50606548fd58aeca09622c62e9a858a0b034d45dc5ec727648c92a48290ea52b5a622d27,
  0x9d4e44d32b322a59a4e35cb33e8b37e8f953aa592087609923460a991929110ea91053e9fa3e53d41493a7d826488754a15a650493cc44588b4accd81a4e7334,
  0x2c588ff5da762decb549f2c923a2c8d6d393cdc4f5625499a938afc0d279f909579271273eb5c3152620462a4e2eaf0fd33682991328185d9fb033ea4ea70be4,
  0x44e1e8b49d06a708765916415fe8f9171325398b0342576099296128e9039ea1da61ccff47c871965d5fe8fc150632f2b32cd310645cd365a56fd1ae82c267e3,
  0xa950e56b4c32e062c49ccf4a5c4ca48c5326566bc0d279f864c5d5e244a920aa51624c94a853344f56f87b448999aad45a0c98a0a4062e95898a2d5a62903296,
  0xc526256a726baa489116818ae9912614b3d0999cc0c52cd50747c4cb5e0a0853eb44d710aa92bc4098298
           ]) (by decide +kernel))
          )
          (br 160
           (br 86
            (chk 7 4 2 2 3 14 (p512 [
  0x33e61e3348ac0458a8b0310687a068b3991508b98c0d017f88b11e4595e4296424c8f44c6b309b65242c751f4851f210d6289a2c45cd21b4f93e90a8363b24d3,
  0x8f10a48b1c7f9fc4c96252ccb8ba270922628963510897cabc3f8c5898d68b076859f22255e3e492a629ba3e6bcfd1629245a26b
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 19 (p512 [
  0xa56685334dac910f688c15152982887b450e3043d2e40d65d40c8b47572a2c14609035ca1d4e27a8e98ec11b53e21caea568e93d8f87fa1d8264a6436a44fad3,
  0x2a9b9f2122c535ccd57915304f993c5c94acc7ca2e425073e48fa129ad4d1e2b71747e6e4c5ff0f10a494fac79e88986759a44988c1595321fb65489f4459024,
  0x22e1e3f927102cd3f6060814c974758b98e225f2873e8449844994503a63cc4fd11f819fb29424fa42ac4659666690a21c5d3355e3154f4ba6857c5561137372,
  0xa0422e7f291224d912424b341c7ea9c238e69358c0c408b333532334b31a4b1498aec3d2744d7d53c5c20e5645b1c66be45998e166cd3f61e3e4c720529849ac,
  0xa9f57c148792744e2e21eb331c9a922874296211f4259e993e4459f28f06522aca42acc8a82068b19cca91599f29b0733fd174c9f257966896685913f92a3e93,
  0x8c24fa1d4510cc9f89ba8a9f916cd4f5f283a64b3172a7116848e69f14b35d0f6888a639278399eb10ca4991d5c89f63a8ac142895b14cb122f90b951512588f,
  0xb4b14d845a6c994888b0e645a7a598734f5829918226566910fe6893e27d724fdfe8931d8a22c66c9483aea9914e398d12ce1e63892ac49915606910cd4c8c54,
  0x3e3fd366882cd163399e33d5eb10a74dcc75890ac18e848b05f20f93f90b3f424811cc66840b066e6727eff4c9f4224b14f85d0fe39a253217240cfc679cc651,
  0x18ec14284f936a9b1512f90d27e8733f98252c73439b124e26212734fc8f6693d474339168e9fa734288916289a14cd7fa6493a6292884b1c7f4995e41ca72cd,
  0x136b90893590ea592226d4b3ab143a986688d1494452442cc8a9327d0ab109b89a7a9a857c94c524467966b166a04
            ]) (by decide +kernel))
           )
           (br 165
            (br 152
             (chk 8 3 2 2 4 16 (p512 [
  0x30f216608c73445899a778d8a71a29a9964a42e4e40c43d07819037cc949a9f294c9c85ad281ab71b116c76484254a5499281c9442e9b2727f1b0c77ec75a737,
  0x693530c46d093eac54e5750731cf99eb241531d166458ca68ac458ab58e13d3e477a7ace361554752758b2cada9dfe49456d2559b1ca1a4eff27b1b26a81a9d9,
  0x7e2654f30e2a31d294d64a8d909265259393f1ae66c6c7cc9cff2c27fc1d0e0ff8da2a335528495e8f14f5696620d96931163e9969158884a8e94c9d0346cffa,
  0xf90ca28a94a72162b253a0ea1c0cc73e4ca27f1daa899206a74288391ea5304af29cfa2bc511f552872
             ]) (by decide +kernel))
             (br 148
              (chk 8 4 3 2 4 16 (p512 [
  0xd69c9c859492045899a56dc62a11f3f1fc2f8a4ac4c33fd3d6626f3f2bd15a9c5c33d0e2cccf162ad648d3206cf28eb30ff8d9a71d828d32a4b3938c52b62ea7,
  0x4d09a38910c32c4c78d8c78590b14958e462a2e262aa31b33d1595cfc545ae67d1d92b3161215f214b612167e1fd324545256254accc764899132a6a129ea94a,
  0x68d8b4c750b1af0514346e3b3d1695295282a14ad6987ea64ad19a6595aa942c9bb1d92414c913269a0ac322a69a0b4f11b53d7b82b4464c26573f0cf31e7e4,
  0x4cc251d46c8187fa9f1b424af9ea947fa0611f37859f23fe0a1871b425439e81ad0533d1e34506a510ea94295ad32166382b4c5b8c0cc78ab240a56bc753742e,
  0x15e
              ]) (by decide +kernel))
              (br 142
               (chk 8 3 2 2 5 14 (p512 [
  0x1883a19ae344cb47a941a37b0ca5d24ef94954a194d1415327d0faaf152818faa7438a72d2aa9f249482a3d551d9514e686a50bb29c68d3d25529827d9e95ad3,
  0x1caf0b3344739e8c2185517cc6c7faae8798f033e83e63681ac4539729126e63972c14296946c4958e7fd44a742e4f051fe132d73fe36276a1d464e23c990994,
  0x320c51b2bcca1e955608911952515ebeaaa7d216a20cb277c8f956ac4156367f891578b3539252648dbe44890292ce45994e5bdaf51272a8bfd4a27e9caeb373,
  0xc10ca9924c68a9c4788f3f8e623c294fa478549fd666526f558d8549fcc79d859a9ccb8beb44913f99517131a23e98a2a4e66388f2e55e56a1c1f5
               ]) (by decide +kernel))
               (br 149
                (chk 8 4 2 2 4 15 (p512 [
  0x94e43e9fa56c4c40e9ab2ac484a4a9acf6a2c9172688d14c94e14f595af1b41c515f32782b4c7c9965497245ca953492a0ad7122c52a249b34ad648b9205a6af,
  0x944594992aa481a8a4598e22cb38da4c22d1b24cfaa7589031128ac6d3f06d1f552f90a758a0a4cc2522424932caa29f58246d15135a7a443eb05259c892aa50,
  0x31ca2a3649be4c090733df2911a2812ba9e909a3a9ab114d7c986c1186849091f2a4c
                ]) (by decide +kernel))
                (chk 9 5 3 3 5 18 (p512 [
  0xe47cacd4315e3b966d76764a304d79a94d2bca926459c96164d68b05418928a72650e8a9b53d24aa4a2a41509a6a7aa5092be50b5160a212d129d0e7d2b5a727,
  0xf94d6122cccb2b64a4254f5126a3e6c25ca6e4084d5f369554e64d45489eb44cb479fe7f676a231d533e50b5787f2bd830f0ae16d094ddf242484d34a74eea23,
  0x52163091228bcd549166638c75683eaccad54c96a22a7170fab35387f18ef94d4399029bc242f94f399fe53d373fc6c3f9ae53b043e58a568fa194cd2b64aaf0,
  0x89119a56c4e1660b262f351960ff5346d6618ea2839d3c89858af16e36932edf21f285aa6a1c5c4892654d3b1fb65b0c945c52260cd6924947d1325964a9ad25,
  0x24795ed7304c764830e7a992a43f5ae53a94ad69951344295a37d27a29452be52246d4f052929c8fd1af1b68882a96a2d315a66b264a594628d261a1c84aa244,
  0x48d72a4cd579492b3175395d524a7126539c55ac914d528fa4fd0742e0a325059eb4ea3252d663e7e5456daf8f91f36b9b80d3fc84d353d8287ccdd3d0919f95,
  0x7d53c1506264c929a7ea947d103ae8a94269b050a5b09a2344c78dcf5a6565070ca42d4d52da43347d548d7579372065f5254a40d4953c142ccfa6687d0fb075,
  0x45e921f45d2b5f23e66e2726511b23d075495e4c9f4ad236a7b0b242c4c3a4a1224458952d1428ea16136d753d13d87b0cb1528910b34c95e2c54b613e885206,
  0x8ace4ae9499da9aa287ca4ca79eab22da83be66e20e3367a56a8b493e47ccdc8b8b3849f21959a5b55b3f20a54932122b3668eb39b08d12b256612b153420f3b,
  0x10331e0a31d9269cf49ea9a35cb32e53d53506265a65254e35ca73045494ed3
                ]) (by decide +kernel))
               )
              )
             )
            )
            (br 62
             (br 148
              (chk 7 4 2 2 4 12 (p512 [
  0x2b3ca527e7b09149205624c939548b130cc79e91f5252713656c0c24eb147b1c40e3e8394f93aa6aa47d0945c496062c613070872c60640e4f31116c733e6ec9,
  0x13f2cca527a4fcc23e4a557ebc538c227ea8c750b4dd3d689374fc9bd464b030993395e63a6e44d1b475a235e85a6f3f32e9f2713249c6d2ca65acc4
              ]) (by decide +kernel))
              (br 65
               (chk 9 5 3 3 5 18 (p512 [
  0x498aa72c269a8a8d8672a48559a6469a96061967f2bc95a7c4ad3d495f29b0fea71039ea94c50b3589029917164932256a726c4dac4d1678da40c8559a461305,
  0x64cd31c22ccd4da8ad10cf3154e4f50f4cacd2226e92a3e8d92c599a253842c6c6896cfe3448f298b3a2c9c9394e68985520b392aa458a6c54a7c4591f6490a5,
  0x2046d84cf44c9233924e57c95931326e19eb6494fe19caf1cc5787333be64e49493ace360a66bcf4855fc7f1f2af5287c9a68d94a7f1f2599a2854c81064ec92,
  0x6086d21e2d98e69d5552236ad32cd357a1c4d88fcec9bc98546ab1d4248eafb258d88d9363b09932b4447b1ce61cca92ccc723a529226099484a2a929451610a,
  0xf1b19c9f99e83cdc859fe41d5542d37938ff81cc44993646cc718ec3cdd557c88199a7140c256226e335331b31c9335b243453243d4ed30a52c4c926c93a066d,
  0x33287f288529cc3991563d553e16663a15262cc609448a90a399174ed4e4fcf5166b0e2a2a4a9baae7f898d54809f283a3d52495311f29b488a94c828af93f43,
  0x711b9893746cc792a4e8a944454a58e8c7344a726e6219d1b305f22a5491fc98df64a6524a19d3746e6226e124552746d097c8674251b4cb34598689025499c7,
  0x8ea36734fcb331cff1374ee3a848f52
               ]) (by decide +kernel))
               (chk 9 5 2 2 5 18 (p512 [
  0x33448e98e68cf48ea3692c1498a3632a0a47be4609926891b3fc8f204d19e88eb44f91fe0a9918eaf26e68aa48d996479264591b414549168123df2a74395ad3,
  0xc29392747d1d1667ad129aba91d3e4928108f63a8a295a2a91529111fa29a27f887a3ed13267a4046bc6e3a9920649c3ba7a89102a58d8992a68aa782865aab0,
  0x8f668cd1768f0b181952ff166c724e58aa71b23693b0e658c52b61e5b438f91fe63c3d1f4e5554ac515f263c9c87a4f1b9ecc4688d7344689fd4a24f375154e0,
  0x3fe3e29caad4d378d87faaa5b09ba68cb3721e5d9362ee6f839387346c39ab48d89b2cd2758a4c59aa44da6446e1e2ccf94da44568b236a244d90143e3645a12,
  0x91343c4de7f1f13789a3e9ecadfa41448accc72a415d22d9522acd44f992983392168790f40d4531e9a40d3f31d5a43c8f2cd5316187a134d11e53ab62e95937,
  0x1c3c1f281e0c9e165593e657370f945a9d5a4148120e59d85322bc2985bb288f65acd3728aae90e89a0af954c942cd3253c81a64575f2a748859c9d1b2baa754,
  0x1d37838458caf92cd3626e23a2d4e42c45a8a6393f15d45a491420b49425662a34d3360e4f48399b4da98b341e168120a9bbe5224488f2cc0899b2b44c46c9ea,
  0x4ddfaaea0b2b1626395f5251728af94dcc793845cfcc715e8498e8bc9c8b98f1b958b0be63f3d21e658cb2cdf23
               ]) (by decide +kernel))
              )
             )
             (br 86
              (chk 8 3 2 2 4 15 (p512 [
  0x88e642d2b4a4ff40e7e4258e15cb18dcdd162c42b98f3f16284cdc939f31524a29cc1ac4cd55e6e22d8e116b17f8b18dcc4575f2306cd42e624c6a33587b24d3,
  0x3c991331f1cc8fa6c3a9264dac462a3e59c4c988938e683849131fd4e1667c98e8324e9f550be3f8b1107274998e4dcde361c48714e2d8cd44d071f31c81bfc9,
  0xc545c4c31e128f854a3cc7929538b85988595a3c9b588d615e8f3fe2621643cc47ca061628363c2493a9eaa2c48bbfc41a0610af9588a989c9c95b1e6e15c59a,
  0x23684cd515494639f28495745442a4a66c0c692887ab119a54884b35032a4e63355e14c9163a1c47e760d2a88ff35476364d8
              ]) (by decide +kernel))
              (br 105
               (chk 9 4 3 2 6 17 (p512 [
  0x2caf7ca0c3467a6b8fd4561682927495f289043416162059e2070b6591b1af0b2168dbe4d68f0aac3d079ba361f3551f30523a225f268d644a21f3d28a9d0ea5,
  0x24a3865a3c6b8799e8384fc6e3e46c8dc75099492957495c7423c818da52338a241a7e4ea78291d1ad0b0b3272870715235e0631881c74af9e86340e0a1acd73,
  0xc6548433a932d11a24ca063a4f436c2c9f24aa491f50e7b1d2167cb5d228f1fe5c8c35786d238ff32cb92720b91caf2e91b424d6830d19a8d10fe40a7cf99ea,
  0x236c11831d1b460a25329f11d459863f8d754432cc432cca817c832c6322c9936d55a221ec32891d0c232c3e561535a3254a4da0848ecdad119695be48fa7e7a,
  0xe659126d4cc145c883a1ed14c91e0fe67c0c2ec4b22c8e3591f0f06b9b91f07196988d72753a1c344899aa7220457d4e449767a29d0936a3a1ccc74191d32d52,
  0x29ccac10f4c92e46191646d5d4f45c8f954c7460b0d4e34494be43e5831d14
               ]) (by decide +kernel))
               (br 65
                (br 87
                 (chk 6 3 2 2 1 11 (p512 [
  0xc8da123685cc24a94950214540ae5130526a58840ac5359292561c3c82a2e1027fc149345cc91f29b4490548b14ad87a43a2643d2746c2e9966ba7c36aa60aa5,
  0x22c9326
                 ]) (by decide +kernel))
                 (chk 9 5 3 3 5 17 (p512 [
  0x63bc2cc30c193a7cba439cc21e8f689820e647b44c12e9627f12515860a2c670f6363fc8f27a5c9831b19f0942836c3c8b5491d494a907a7c9831b3991e0aa5,
  0x726727a8da16910daa94389b2ca7e8e68aa2c3fc5145a3691092478e622c9bbf9fa8526e7fa367e9fc4091d68aa6263050905d48952171223fd0a54c3c60a122,
  0x4c92923c734fc250b051fe47842bfe6240881195821cc3d304858d81ed549887a84bf46888f3fc49269fa40cf49ea2a20668df4a25d14e2a49147936655889b9,
  0xc3c11261325f29c8cd13e539843d324670308e1d5821a253be522649b43987331d3e404cd475321669948903648735c974958cd4d8ba1725d24c6d53949224cd,
  0xf45a258a324b311c60c744f936599fe6b912cd0ea3d0911559a1829f26cc28e8669fc734c88da3a339354f271624c86132892304c71623aa4a3d8e9353e53966,
  0x29166d175224ac9c974911170724a894c8a723e8b31c9f1fc46c4d2053213522c120693a562931b4e5298e89c9567af91b4399f281868975325993e26d2b2449,
  0x93a06cf225fe854cc3c7f925818811551e3682a4e68121e59912751345d1b53e2522cc89929f2a924ab14980d194ab912958ca7319c6d4d8a926c4d9028b3449,
  0x4db340ce35acc77538c33455211cfd2a5164dc4d0a0fe459acfd0658e8a29ac4c7fa2a1740d454ff28b3458a263f4e66681963a689fab10d2608ff13122cd8d8,
  0x2ea148b94e6d26a22c9b4492249448ac4f924a3f925848ff8da7c32a12931a24251b39a6d9a3e40a28bac91b1a28f0a28b538430c2c7305264fac43fc9119562,
  0x1030b244ff22a4de4a2a8ea4caa493a2a84a4c2ba8b30d52b306540d1639a6c1327f3590ec50914c8452a56219a8b24cc7162a935859c4ccd
                 ]) (by decide +kernel))
                )
                (chk 8 4 2 2 4 17 (p512 [
  0x996266c3e2e0cd4da14c5062b0d325891b66c5cc79bcf45493245caf4490b30d662443285298a52b32628912624499599aea923d0a21691628899a4574154e6d,
  0xe87721ccd2ea1447e1e14e7fa283496145c3c539fd1e49e52405053151f3345250a6295b3153253c3e3643c42922cd174c57c885638cb2ccc511cc72627c90aa,
  0xcfe3bc948b32aa5660ee4588b81c95369108b0e2754da6422e3bcc532891371168bc4dfac50894c8b3589011322a4b30cd378093713335513222659a43a44b17,
  0x2ba8b424878cf458ca57a0422d664d8e6932be9b8829fa65089995167559aa445c05b19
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
private theorem main_closed_0 : ClosedState 218 (rootR_0, rootB_0) :=
  (br 70
   (br 85
    (br 137
     (chk 9 4 2 2 5 18 (p512 [
  0x432cee1fcaa9f6ff23a49a2e2153868a74ff29d1256ca745468bfd2a29d1721253cbc539f6ff1fe8b5694929d2145429e3a849f682e34344d62b92653a261e97,
  0xa5f64b420c6b2293c569cca98b9aa45c68da40774e99651ce5a256c74d55291748465a0487a4df20a35095b418a8f90e2569cc56c54d5848fb2843ca4c8353a2,
  0x4246d474b64e3e61e1feaf4b68217cff21ead3148da832f458c52b48ca832f8492b4647fb144a4fb8d9165128293a1e93283092572d53c5427672518e24b5352,
  0x8b6d501e946f22d9746aaf2579f3271379c8e693cad4229ccb254af2e657a850f909271165b121539172b5688da8490bec590a153c5c50a2c50a9248ab50aa52,
  0x8a0a84c532e2e81196a5ab497a9c49d09164512e9521dc3392aa99c8955187d9a22548bbb9f3392a442cee2f9f2cb28d025e4fb4884a8b64389521c7a39ce4bc,
  0x1a2c51dc832a445a840a2c517892485965bd424b236bf8fe144af849166586b32e2e93216518689dcc532c8b97
     ]) (by decide +kernel))
     (br 65
      (chk 9 4 2 2 5 17 (p512 [
  0xe15a4a996a3bec43b4466868a449d2f94d4143e6b7f91735d0915e44a2a244d6ff2127d80e32d17a79fe5f4089ccc4f92b4af1f64e4893e5a234502cb8794e7b,
  0xd290a9c8b8ac3c908e21c53d7d9a210f27b4410e9d68ce43f4d1a0a3b4d08a8ec54ba28c659a22f98a451a2372550253884abc6949a246889d1768e4242ecd55,
  0x4e3e4629fb171ae53a42ff4ad171510e5889612e6a32dfe3344f21c9552cd129cda1964b4f453a4c8127a459024d22ed17c89688442a425694948476589f2fb0,
  0xf90af6b9fa3e52996a565d4b15043a99a3146e505298ba42ff08d9fc5f58a83473e446d2d0a37ca5690e449522a05f624e8db5d2b1469ea8295c5e120feb1485,
  0xa96354973525a4e5f66895aff0e65899a8b0a1a09269691b6694b3350e2852a6d13e8d93d46e4e6b87f2bc87259090e265a7c51996248af52ce317408af15d26,
  0x296b12552140c8b9aa5692c90
      ]) (by decide +kernel))
      m0_sub_0
     )
    )
    (br 65
     (br 137
      (chk 8 5 3 3 6 16 (p512 [
  0xb448af02b578d256b248dac43264e83c24839fea4cb45895ea58970f8aa9c6a8fb15a589fd0f324697c8af20a87902b18387fc654515a33a54a4a7ec93162a8b,
  0x7ab44899352d095c8d22155a5bc9693a57d2d7b2f6437d8c949c939274e552569ae0e56c2b13b43ccfc99bca32bdf226e649bca38d8a11212bd2d678d2519aaf,
  0xde1bd175c98a3ea3c33d158c8fe355521fefb474d546d224a884a2e1ea847cb148c9f47c9aa58bed4612c6aa86318637da2e610cf509aa6f0f943e8e379927d4,
  0x4a5f62d8fb41d628bae44e9a252c84c5450be562548c98b94357a4c5799e5487fa4315224a956e32454cf4a8cf68a8c46e9695b148c926578a3ac493324cf308,
  0x1746a8cf324df2b0ff1b13f3fc908519aa525d67962fb086438b6319c48c921
      ]) (by decide +kernel))
      m0_sub_1
     )
     (br 69
      m0_sub_2
      m0_sub_3
     )
    )
   )
   (br 155
    (br 156
     (br 142
      (chk 8 4 3 2 5 15 (p512 [
  0x242c7f17c7ea16d72ae83458d14c44fb5c989f283928d33f42748520531629a68c9fa4f9055f53aac93a422744ea7d7230445ad69f33d4e1470b44c4bbf55741,
  0x858a43cfd22697d2c62b2c47a2daa3048b6786f20ccb34c8b5ad3e614a357c8313ea949cd38da9c8798a93a32859ae0a93150b899aea12a67ccb4659fa89dada,
  0x66929a2b91a221683a26a5125346ca7ea7572cf2d226641a92c535e0a34c68aa4979690b8c8c12054222641a859ea317244d058ca4e7e84b5193f4d6d312240a,
  0x10735da68b25c879af33344a1131929a249527345215a53e415aa21f534c4d148666a927a8d9fa596ba9090f23c8d91285a7e
      ]) (by decide +kernel))
      m0_sub_4
     )
     (br 142
      m0_sub_5
      m0_sub_6
     )
    )
    (br 63
     (br 85
      m0_sub_7
      m0_sub_8
     )
     (br 144
      m0_sub_9
      m0_sub_10
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_1 : ClosedState 218 (rootR_1, rootB_1) :=
  (br 144
   (br 85
    (br 143
     (chk 8 4 3 2 5 16 (p512 [
  0x9ae62b4113611aa15d96b56c472bd173e54a3448bd6cf94b881d052d45d6729053cd466cb5377c8a51769bbe4b910e8d4593745e524b4cd35c45c555ba0966ad,
  0xbaf951e1e8c88982accbe9776645ca2c5f345821951355450a5abb334d77c889d5d03182669aef98b8d12e48bd6cf923d2e5f487a277f45d6628450b4cc13346,
  0x96a1f539a9fe12d43ea65d3368e992ba92a56968a52ec574da4e99a732266b05098cd5a226c98a0ad12d53226335454f953a344d5767c89bbe53596a33171522,
  0x9d4b6a62629e9166a7fa949e96b4966e29cb54965a1764ea5aa74966af927a9ba5a3349d1172d20289913
     ]) (by decide +kernel))
     (br 160
      (chk 9 3 2 2 5 17 (p512 [
  0x4a2c599ae22d6a418e91d08259a66524dc6388557c8f289dc4ca6b530d25d9ae2758f277c85dbe44248ac72648b468755c87cb1c6d40c69c8c69c5487acd42ad,
  0x268cddfea12be32cd156cc71a25c936c129dfe594c744cd1938d3335f21fc8f335672b09d22c8f1d5a64554619af922d5ed711644e2aad9660558b8a4b522a4,
  0x3215e53936b57c8d322ccd2e62a8f09987a0a0ee997c8d33464649d1731e2a43d131fc22b1c63aec8f42887acd034dd17226c72bcd34e83458e919031349c919,
  0x24d0329c6b7fa6c65a2e274cd2fa09d54d126a66a0a5c8379969d8e89d26d337f09d8999668a9e1e554a7344a5c4c1bd5389ae629ecf2722668c5ebeb303d669,
  0xd035aa0c2d51219a991330f91982d118225c7f95f23455961fe9395f675562622e6b22eafa1ae410446b44ff13ab3c5cd6a715e344874144395f431653b9ae1e,
  0x3691a31d034ea2449d0f8b98e6b11c45
      ]) (by decide +kernel))
      m1_sub_0
     )
    )
    (br 160
     (br 86
      (chk 9 5 3 3 6 19 (p512 [
  0xfa2d158b92923c3591e5d92e65b1c63a7c8b7c85dcdd2d464d31767fa2c9f8fa34464ea2152e2862ccd4b112cbaa2a588563a1091bc613ab4e520b38312d1ab9,
  0x1e84a2a83a7e864252d12910a6b50a1e9da0ccb8985bd294b49734dff232464c8c23fa070704325dfe63c551620e25c8392e8f5d996c71969f0b3c8c557f98e9,
  0x8e224970ff40d964d94f4910f65c1d3e424af8c8ff06b0e72d508cf0faa125da665b1c18e7d23c7316ca12e8d69f959374a41ad2b2ee0e34e2a5bd0f2be12c72,
  0xa861e0e65993ea1116598c267a5c33d2f499695517667a5c5da864633c3e8e6429168317667a5c4192f2345632b11964d9760b1cfd435b2ec5da773721e37b2d,
  0xcd71f29ba06bb5082924d2d0ea5906b4ca85a634c22c9f5a8751ada644cff96a66932912b4ec4baed8e678929030eb13490356391667a4e972aa8aaba2663a92,
  0xd90b0740c1f453ad9ae8918e8ba75151fe89a6e995090f1067d2d48b94e379a65a904419422865a699d6a31d286c48bb44ccb9399e1665a1856a2cd0325a59b1,
  0x6b4191542f919e43ccf4b96a2d5035d8d322e9d1373fda69f2cc20cb31249d879a645c8334b1eb634c970453f49c4483487452c70b5aa927a1a26a4d4e2a177a,
  0x9e5da2ea110f5153ab30891d94e43ccf49c4ad328f9b93a274c71962744534932cf26e4d97663c9d2e44d271274bb1c5aa3d0627422f2da5b1cd70b58998ebb0,
  0x610a277112419a62ec8fa7e7fb4d0f838d32d6461247fa0e574b8d36262a8b22a22a4bb4e0684a0e455070e6611dc4dc9e461a683d4ccb1dc83c9e1e9f1fe359,
  0x274
      ]) (by decide +kernel))
      m1_sub_1
     )
     (br 140
      (chk 8 5 3 3 5 15 (p512 [
  0x4e62a746828a748506d4b49d8f95a929033fd55659254d82eebab5c7d1753d6c45eba6b91735d5a45cd729d3b2314e205064ba0ab3143ae86d56d1f46cc53f35,
  0x65ae9a457b0c34881225872d52a0a31ccb20c65abc659425cc8c18f6d9c94a4bb0d0910947a3e619094d8ff65cc489b3c3690623e8b678a12aa50d964633cc35,
  0x48d2e22d6ab118e2d4977f9251a6a72d64e4ee3e9f4eada424c722cc312b4dd9e4deb62a28fd6e776d46c143042bc69ad99f5325d3a131368bb5d0daa995b263,
  0x5d4a945d1e2de9d2b53627566971762896248cd331cc35285730c8f4b8c7598b5102634d77f91e9f51cda5c4639669ca4a6794414b7128ebec316691895c94af,
  0x3046531c2cca51d5168dab44f89f3e952b526e2b6560ff4743d31598ad4fa841e98631c8b2e93b296da424774e95a5a8ad17ca58b9528d0be50906
      ]) (by decide +kernel))
      m1_sub_2
     )
    )
   )
   (br 75
    (br 77
     (br 89
      (chk 8 3 2 2 4 15 (p512 [
  0xa8492913aa2a532d416daa890144cb9193251130993a0657e47071022059a58834ae49fc95134e88913b252ff09102d1558c33e440ac50b1565cc14a3c4d1f0f,
  0x695a23ebe2c5751b51d4a4b0a724e91394c9e5a13b391ac8740d568c92740e0a13966ca4892e485518b10fd3367e81ae481a7481a267eca4ab91c7c275454a65,
  0x59c378812f93b4b50535a8f3f1f28296259c1896d032ba3c416ce47c2d1313f6
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 18 (p512 [
  0xa7268a342948d9b9035599b0f22a67a0e51a4e48ccf848ab87942857c89ea1ca1ac449ccd91838b35124259e504cd13d2387869124829f4a1cc8cf57be53a81,
  0x242e12a30c15857b2ae3e2c3372ae1e22dfe8717ba1ac60625b0514a8290e518c2449427d334308b166a063e9943047d8fc7449c61529426d0925894a1f44da,
  0x95c2487a4643c0e0e4749b91f0f27695a3ea1c0dfe8b12b8f88ea9473284b19391f51896a0aa52158262439ac4c3848cf20c753fd16414873361e43cff0a560a,
  0xa822c48fc1606b90715890382a268f11947972819cc4c4659b962388c1278c132d1f21e0656a761e0c33353a94cfcaf19a8f11e399823053b0f125b691321e82,
  0x655c248188fb44ce96bfc3e9729d439b4848b9919764251542d632edf220a9b9764a4bb68cb44191e8e8f91b50f032323991e7cc5494abe3e30c752248d2d427,
  0x1095c9d0f46c243114a753589123c9d0c6a51143187320d4a1cc8a5319a52ac687aac4e92b9f86f278d12256343d568d176697c8672760648cf92ac2e4cf0320,
  0x6453e91d0bb2792b3599cc110fb0956a18d640e3e8727e0d73f48c6319e1f137fb4428294c9e0a23475057159764f339291883a95c6912b93a1e8d84825a345,
  0xb90594ad1a42b3c2c48781a5a2448531c7e5201f9fa128d2945298c21e8d3893c93a1e85479032ac5094a5915b668d6633a8959228ea3c819cc49d1e4f1058fa,
  0x33522274cd449cc919fa39891a340d99e73112ab93893a4684a3440ef6ab206738789fa34469ccab28a224611c4559651b2b19a918f83890311e128d11a69428,
  0x4d214388cd2da068ea3cad0a1244ca3891e19d0b29069438d630d0a0d7631a50344a746499a
      ]) (by decide +kernel))
     )
     (br 71
      m1_sub_3
      m1_sub_4
     )
    )
    (br 70
     (br 81
      m1_sub_5
      m1_sub_6
     )
     (br 85
      m1_sub_7
      m1_sub_8
     )
    )
   )
  )

private theorem solve_leaf : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H2 := by
  intro c hc108 hc121 hc217 hgap hdisj
  by_contra hno
  rcases hdisj with ⟨hm0_b91, hm0_b93, hm0_b97, hm0_r99, hm0_r122⟩ | ⟨hm1_r91, hm1_r122⟩
  · apply main_closed_0 c hno
    · intro x hx hbx
      rcases init_r_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr99 | xr122
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr99; subst xr99; exact hm0_r99
      · dsimp only at xr122; subst xr122; exact hm0_r122
    · intro x hx hbx
      rcases init_b_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217 | xb91 | xb93 | xb97
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217
      · dsimp only at xb91; subst xb91; exact hm0_b91
      · dsimp only at xb93; subst xb93; exact hm0_b93
      · dsimp only at xb97; subst xb97; exact hm0_b97
  · apply main_closed_1 c hno
    · intro x hx hbx
      rcases init_r_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr121 | xr91 | xr122
      · dsimp only at xr108; subst xr108; exact hc108
      · dsimp only at xr121; subst xr121; exact hc121
      · dsimp only at xr91; subst xr91; exact hm1_r91
      · dsimp only at xr122; subst xr122; exact hm1_r122
    · intro x hx hbx
      rcases init_b_1 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb217
      · dsimp only at hlo hhi; exact hgap x hlo hhi
      · dsimp only at xb217; subst xb217; exact hc217

end OMA.W315_121_R2_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H2 := OMA.W315_121_R2_H1_R1_H2.solve_leaf
