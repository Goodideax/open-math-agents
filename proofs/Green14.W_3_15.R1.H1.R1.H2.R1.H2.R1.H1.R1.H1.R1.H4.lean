import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_112_H1_R1_H4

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


private def rootR_0 : Nat := 0x2000000000000000000000000011020000000000000000000000000
private def rootB_0 : Nat := 0x408800000e000000000000000000000000000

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

private lemma init_r_0 : ∀ x : Fin 218, Bit rootR_0 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val = 101 ∨ x.val = 217 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_0 : ∀ x : Fin 218, Bit rootB_0 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val = 135 ∨ x.val = 139 ∨ x.val = 146 := by
  dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem c0_sub_0 : ClosedState 218 (0x2000000000000000800400000011020000000000000000000000000, 0x408800220e000000000000000000000000000) :=
  (br 131
   (chk 9 3 2 1 5 19 (p512 [
  0xd192efa0ce49097e16ec7a799e2374f256698d390a733d2faa7d6d477c88aab61674953d3d097e8b324d0d49ccf16eaf16ec721b1b19e8d98f2b12e72c4ddb4b,
  0xa4934c91b142c5618b9986a0c9d473348da4f3d4bddb4511b7c8a3d2531292a71a63f5c6f9216f51eb1ba79132c472a9ef2778126473d4bccd768b727ce53f4e,
  0xbf89d5c2fd1346d215b96b53d2617eb1adc5fa4dfa46c549ea42adcaf7c87ac850997b4c9095727af94b9fa8a9092b43164284be54e212ef31519a08c519abf2,
  0x465413f453dfb498290512b9094f8dbd4ed618aaa62a9a7d0b262c3131aaacaed6683299e769cb094549d98627ccf57cac504ed30f071b9e8919bd5f46c49986,
  0x4e3b192746ef648c91a8e46efa2fc9731d1b5bd8caadedea0e69498e71a37637cc847e88da151550a3239485354fd46c8daa5155f884992a7b3c7cc8e4224721,
  0x5129959c76357c542a6263d58684861e0c66a1327a68bf53cf53b67a29262e0c6497f3d27aed44d0515afda08bf44ca9454cd98c6c9189327b0953d2323624d0,
  0xbd09395423f60a56d231663be567198b094143bced2aa12b19e9052cd0d3bc77cf54631ca494950bf4e34f505256ef66c9c84963314f51df3d4164e2fc77cf50,
  0x2aacd4bc6a9cabf1de7a90d3bed25955b4a6c62
   ]) (by decide +kernel))
   (chk 9 4 2 2 4 21 (p512 [
  0x158e4cd871f7c8cd1fc5f8c54f4829fb4153e761f2fd4468e61c6c1f49946d0926d8e77c2c319df2f15e85a0a7e93350df23f5a63f66b1f4f855b4c9d5ed4ee3,
  0x423d4ef1a56e304b94687ab05627d13b330c5509e282a6482cbc555fa859df236392313648caf26d215b909499871b0fe34d7eafc4c46cd35bcbc3bc96abe662,
  0x3791931d6229b093e67a67bbe663c48997e2fd3f0b69c7c9da3e2de2a5345b956c54651229381859ea4151323677c2cb71625b8974e8972ddfb0910b3bd09519,
  0x8ae9d2ae9cabc86a631b0261da379363799a369f66c2c7692f536127c889454b14be86918ad3b4f13bc3c60a668cf9398f5785a961867698f4b898c71154356e,
  0xaa91ea789fa284af31dda31ca33c6ce8299e9f5892b133868ed3d5833f53e435494ad1949b4ca6a86ef1ea77a2a5355bc1a0b1b5f898d552912d2feaa8cc2459,
  0xf9e27ec144bc4d1b678c76995744437e7caba6d77778f15252b35c1dd4633933b3bbc37acec710946dde6099e8f3064158e77abc94929525ea21aab34e62829f,
  0x2bad92f24297d6d8a454af9ec2622090c6f02aa92ecf4c4638cf938cf8da8633cb7a6c2433e36f921a28aa6c3702aac8e66ef0af4f98e2bcb97ea262524fbd44,
  0x508a324d7e2cc8549d93093c4f528a8aa9ef90c94bca1336124f6828f8d8ed56d6b4a49d95d536b70915b84a2b1b4be8646c28b1b50ddb0d466461da90c9d1b1,
  0x99b3c34cfdab8cf999334165b5f0f96998e8d9db2f0c9b3eaea689ab3d5b2ba9f27b4d84867aa654d5e4558f093554d95a72979271832b4a6cecc61f4933b515,
  0xd346d572f6a9cf5191fa2875d3b69625cfd
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_1 : ClosedState 218 (0x2000000000000000c00000000011020000000000000000000000000, 0x448800200e000000000000000000000000000) :=
  (br 125
   (chk 9 3 2 2 5 23 (p512 [
  0x7b0ccdcbc30cd53fd1c9e8cf4bd5a6294ad78d89f29454a1aff1aa7fc7da6485050b6bbd8a86d2cb6b0ab090d54c6c3fd5ad30d5aa98a86ae65a2bc57bfd9b11,
  0x74b20a4153133d1e7ed6c2bd9e91d0cc384f9fd9f4715e97a8e67a95af1b077c0c819faa7a7b4b94a8a5163e28ea8d2e5e52d03416423bc1f8b3578e6cf0916,
  0x2b53d86a12ab77849a144995f4b0eea91fa2787e30d4357a7c78a9660d3e97b243f6923f67a91678eb15a52c73438592b4851ccee7fa392327aa893ecf12f33f,
  0x4be1a3fc6b9ff4b49ceb89897c35de2c6af1cb132b63f2d1727a8ef819a65e61219f4b58caf3b51340c75ac681ca6872132ead8c38fa5e40d9b0ad1be1b2324c,
  0xeeb19e6ad169a0b12cd4193abdfa5168723212899a681a972f163564ad5c606578ad9dac34eca893ea0abcef3fe4e10349ec3053c4ada2c7c948b333cd550cff,
  0x7295ae28693c25137f8f981ca41ff27a6ac2a1a62ef0eb44e52cf07fd356b9e98a2bcff86ac289c14819d67ca263bc19d5ec321a82ac4a79df0315a81a4e426c,
  0x14b40c579a67f9d630d662ccd77e9aa4ec72b0cd32bed714aff84ac2818c389c9c55a765294f58d2
   ]) (by decide +kernel))
   (br 97
    (chk 7 4 2 2 4 12 (p512 [
  0x11e23c4c9af99cfe1f95f51d6f4789d22a8ca3e9e127789425b25c35aa53f0313e649ca324e51d8e55491b1ca3952e8c99250c0dae2cd6740dd658d1b3adc71f,
  0xbf257230af2fe56a3c6d6b17e91d0c3959e4992b212bf91c6432f1b829aa7a8f989a4ee307f8da4e7cb5cb0aae324f
    ]) (by decide +kernel))
    (br 160
     (chk 9 4 2 2 4 21 (p512 [
  0xb5d6639a6f93b4f55f84bcd550ebaa8c0d217f9154bcc749d4346daf1324e51e3681a2a48d4740c8aaa269bfe2640cc71bdea2ba93c4d091fe84cac89c6daefd,
  0x328fd0c42aa5ff051fe779923fcf9314cd28e4c95e72bbce38aa362fc7fbbe1240cff1ff3d1ff2f8c84650977952ff49890a32ff24e0aeb0e3274cd639da7582,
  0x6b8ad35e13531978197e49bb6ae12fb1c5503a1bfc395274f8b9284f54658e275ae574f113d8da06574f14c94f613d5c622b034ac81cbc5caa660ab75710329e,
  0x71866a429eaae55e12ef29e0719063be58564c76d0e42f50d738d038aa324645c90950c0c9ea2a76a12d3978b1af698b8d1f1bc8f9c684aa3230d3848df5b22a,
  0x4849f25f9e23e509394bf4f9932f8d90993872c0e4625f091579ec0cb990bbc46d43848ad3e51581b5c2c266a7b153c4f922ad71da7293d8aa86a781c7c4be36,
  0x236f90b32e65e3e
     ]) (by decide +kernel))
     (br 118
      (chk 8 3 2 1 4 17 (p512 [
  0xa988a148d3b1925dd65cb8c947acc248d74ad42b177847aaccf8982861a7abbc3f99f133c57257d23578ab3164ca464272eef34c90c0c50abd5a12ab2b3dd71b,
  0x57d2a433d8f84faacb104da7d2b5895559a52a11d459b35de48ce522751038a1cc1829d436929435dea15c913324919fe755a55110d4a5dea156c0c488ea2c5e,
  0xca3945dcb186d3467a33570cf89cbe564bd1f44e4259bac41922456264f9ea34c95a1475609312ae24a86978eb0d6384dac4215124a99a4da9c13e8998a1ac71,
  0x4665647e8691893bfe4230690abd2752d094ae2aef0ab2c52369a1a828ab9390d7fc4c4eeaa2c4c10bf255feadaba8e15ccf21d652c6864145fa0a5cc4d2747d,
  0x2b52f109a994b2ca91ad2a9c9eae978938ac34d6aaa7ea7c8a8834fd0c7acac2b75384a528ca3e
      ]) (by decide +kernel))
      (br 167
       (chk 7 3 2 1 4 13 (p512 [
  0x49830397ad62569794f0313253a62ff8890929c81dc4819732b3262a5be464250393b8c7a8f51d52b09395b8d8e67833952414a14cc0dfe40d232ac43bfda713,
  0x8c6f958d73264bd4f217a87fd5c2ac577f98e78923b7a9e33030b7c54f135466c8559819ea4adf2615154bd595bc52e229795e81cac95cee12ef0c54c5fe15a6,
  0x1a69f4ac699ea9929c54d23538ff4
       ]) (by decide +kernel))
       (br 174
        (chk 8 4 2 1 4 15 (p512 [
  0x79caeb53c64758ad1f24c62a7aa652db09234ad5f2bf6b28f6127a4adaf097e829dff0352c7fb3ceb1d6bfa185fbacc70e5759a7153d5031a6ff2a284cb65f13,
  0x9d09978efb58ef2ae8a94e6bc0e872129a639ae29b7158c8aab74327ad77f867cbd035fce35ae5633cff40e461366ba7c156c581a42334f14fbfce514d50dfe6,
  0x78a62997793d29d091de81cacc971c547c9528a884abed78185fcacf9758f177c8c5656f818c98a8606aa6bb153d84923538aab4cf13247ac151535c2bd037fa,
  0xaaa9aef27aa69fae31fe4b53d13d84ac2
        ]) (by decide +kernel))
        (br 181
         (chk 6 2 1 1 2 9 (p512 [
  0xc552d270cf7ea5f0926486a4e959ea2c5732b24f6232b50d2f84bbc88a0a256f98aa8a31d133f6124554ee321a2fe26828cf93889926f9233055385fcbe12eb
         ]) (by decide +kernel))
         (br 132
          (chk 9 4 2 2 4 23 (p512 [
  0x1d5d132771b75cf434c4ea5aeb89a0617e911a6d7183b19af5b545fe284bf25c95b34a1a5a6292e434e55fc55de3ad1b3bc3992ecf27d030bfb195a6bbfe7b2f,
  0x78cf54dfa2fcef0c577a273b2af537194d3f511435291de94a451924e81cac4458ad71f240d46509578c9a6434a15fab4aa9ae4ae2249dfaaba7dfe40c555fe8,
  0x9dbbc2c5d6cfb7850bbcff286a69deb7a429f71833e36ef163abbfc56afae515e95a36e30af7fd0c69c8eb7192064ac95a32a6d4ccf1631b1223963695a233b7,
  0x2ac9d98ef98d9232adaa49cc292740d5a40ceeef2063be232b2771b2361b87ca2aab285fe3798ee34fb1455d3ea19ae40d0575a2629aa52fccd779ca276eb0e5,
  0xce53e4779fe8aaa69f818fd2a32b27c3f64f5571871aa658bf54340e26a125648d2b4855a3bd9a29cc0c3549a99030ef569930d24664b8d13a18a5bbcff5de22,
  0xc5590aa592e9685fb3d034b6de143559922cd54d794881a5755729538a84fa76bf66bbc17f552b6ad24e9f4ae1a19ecd9caadc6cff4ac93ca5157791528656bf,
  0xfd1b44d0331e8649caf15e93afc91a96d37ec343ae36bfa4e89a567e89dbaede24635d549f50c3fdf28193ead71d24728f90cf54dfaab48e2610a4ab4d2b7fb5,
  0x1fa6692344d7e3f64ee333c5357e25291d549f094ab4c154c8aa7cb238d5dfe8d983534eb818eb898c7ab68ab
          ]) (by decide +kernel))
          (chk 7 5 3 3 4 16 (p512 [
  0xac7e8615e93bfc899fed7959270af033251391bf482a3e8c93d8a8ff40d052e319a689741686eb1057588cd1488ab49f455fe63911455237e895c45153264ee3,
  0xcd141570d7f9ca8986bc0ca59ae4fbfe7a13eff66c5466a5e44c5fcbdfe72c845244e99f112a681c7dfe6ba27271a6939fe28a93d258b81ab644cd749e964548,
  0x34d2304bedf3d5263f0525f112470d07f7fd2c225fe7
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
private theorem c0_sub_2 : ClosedState 218 (0x2000000000000000840000000011020000000000000000000000000, 0x40448800000e000000000000000000000000000) :=
  (br 125
   (chk 8 3 2 2 4 14 (p512 [
  0xe13d86a727cb3c4fa1ad73be5f1b067e4d5b35a8299b09889111d669911aaab59b1dee51a6d71ca56cebb6b0e5e3132f5ac9d9af091aeb1a18ad14b0944de721,
  0x43a59d729868a3a5e87276a99e6978885dea63fceda5c45271119e99b3b57a664a54d4be3e58616ef04455a9ec3427e0b4967a4e139a3b95112a5496b91160dd,
  0x4b88abc99a0a25e88a5cf91f293bfccf869664152924e7ec344359a82acca5c455ea92f64f9674349fb7a9e5ed4b97885c9c5952c6f4bc25ea12e60b1f57b941,
  0x771274fb044fa8f31172568817593ecf24ed710b7a93342d9e4cceb3fe3e6bbe4b31ea5095a6694315acf35cac9ff27868f92970542d0d21686a7727598ff35d
   ]) (by decide +kernel))
   (br 121
    (chk 7 3 2 2 1 14 (p512 [
  0x9638889ea99256c354899729d7130ef85929899f31f094b1e1655cd7899fe0ed8591384b1d4b3ae932f0973555a31cff89a3e3b632a38eb9793d7c8ad5562321,
  0xa6bbd2b19a6b8e330caecce530b09dd2d3d84c647292ba5a7a66c445953d77952ff12b35e4e4eca1a92a7887092de9da229
    ]) (by decide +kernel))
    (br 117
     (chk 7 3 2 2 2 15 (p512 [
  0x68fccc9d852be43be32b0cf4ed163297fa66163679874b8f9673bd2f0921a182e52ce0b1316333e123bc7cafe64c24ed38d197fa0a8d8bf2cd3942626425872f,
  0x8abfd0593a570d3e5211f220a7fc9d211ff1f86dac82bb450e0a51ced8d9678fb0c464bf3be3
     ]) (by decide +kernel))
     (br 113
      (chk 7 2 1 1 3 16 (p512 [
  0xf6a6ef27af9958ad3fcef908f94844656351bbc51a16bf1fac715363ac63fda71f4fc245348aa9a82be63e8d92957e2646e8f331137a82863ed57c8f949e56c3,
  0x2dd8a78b1c62c6cff1feef0c162a63211318d9fef924e6998e142ef3e47ccf4564cd42dde7c8f99ea0eaa1fe8fb150b23ef95699218e4
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 19 (p512 [
  0xe53e554e535d135498356656cf85a3e5ecb7e0c135552a6e25295a95b34b8d64396a6a1d9cac96e4ad1b5092ef929a95d1c728d7306b26697f29115a6c7ddf33,
  0x4851bd52b47d2746c4fa367a9f24bb5e16c30fd678af5651321a51d0e4993ebf16f2bd6289b5c3c59225caf3b95944d05728d72b5454c5597c9193f4f125c40b,
  0x4a59a90a5f4352c4fa1697cec28a55abca3157157798290bfd134158a17f1333cff4348590b7e9f27fb5c336a6398abd4d115785fc2d8eef95c24236ed395665,
  0x921a2bbe763bd0b0ef5294d66c55451154fb563222a7ca530d21a21a91328ee448536aacd5691f3b68aef2aa7f95a8cb5e8620ad7484c74362635c66d5d2f216,
  0x6909aea92cc6bb1ce5ae8978fe54c8dc148fc2d6690b5cff768d3a7c4c2b61a31c6395928cbf779f355324579a693ab6161d5153554527a49d0b24f6153511aa,
  0x23bcff0ff779cc2fcf577b1c5fb4d1b9582b8ef54cc7599fec19070b1195897e729fed31de225ff438fbb4679ae3fcf54acd3485522dd6635d8e7294b49c7f9a,
  0x4e560e593a8663c2d4b8f9118da6422a34ea68dbd4b90da5597e3352f8d915abbbc5cb946bd2433ab3524f550e5e31d7e2959b19859272bb151fd0b7f869bfe4,
  0xb59a7212761c4892d30d7c9df157f8e53fc86a5eb0ae298c543fe4e63872c9cd33e5ea49daf6b8584461aff35cef53c778ff3bd152176b39a9e59abc77b1c5fb,
  0x8abd48da22ef22213d93c3482a22
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_3 : ClosedState 218 (0x2000000000000000800000000011020000000000000000000000000, 0x44448800000e000000000000000000000000000) :=
  (br 121
   (br 136
    (chk 7 3 2 1 4 14 (p512 [
  0xf72c8447a325391a558a5b1c7f5650e1fe26c50ad40ec298b345c44fa96064a92120f0334e9657d0747e8a40dfa465232558a13f03668d73ecb734d1947e673d,
  0x12465c91ec724e819c6919f640de224eef1073f60627cc372cc477ab50f590aab1d070ff2b93c4c9490744dca7e8ed818a2b96323bd1944c56b94fd95d2c5949,
  0x3f4e52075510376a66b91de3be0647e673
    ]) (by decide +kernel))
    (br 143
     (chk 7 3 1 1 3 14 (p512 [
  0x91cb474bc2365250c8c9ca434376890d0e82a71ca4867aa2b0c2dd4d524b3cc5fa35643331da77c2c858e5759fb1314e99a8258a42a698a29cc57f9da5161719,
  0x23c9f13e37adcc2bbc949df231fa90d0c286ed1f34d4f65290d0448d3d5355950dfa5dd5
     ]) (by decide +kernel))
     (br 140
      (chk 8 3 2 2 3 13 (p512 [
  0x34252e698ef504a0a8f074244e91e491833b282a12732f7290714e84c0c59a062ce72a6a446bb058a615074bcff40cc54f8818a74cc9d30d2f073fc53b4dab3d,
  0xef769ab311a6d77f84c5ea77d94b28ef3fdeb5d0b3379ff45af95b3fcc138c72ab7072133b4fc84aea423953b52d2138d8e1daaeb1d2b485a62cd21395d72f0b,
  0x21281d3499bd4719eb452ba29e8ea69863ad033bdfe3bd473fe0e35612212a7c1cff9dd2c47847a12e5638b357d2f130a09aa6f81a127694552d5d0
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 20 (p512 [
  0x78b130c7cde48193f8b09d78ace0e89b567a4cc639de5bcefb68eb4acef9ed04af9df470c72835f838ad77c2431cff130f9296da84cbc49d3b4cdf669a7dcb21,
  0xda4b9d6639fcff89852c24ff5954524660c0c2cf894e6461fdf22ab4130d6b83897899137dbd42cd5a20f63424ab4a891c1e8a2acfb52b34609f284a0e9da7c7,
  0x25252aacc9249855bbbd0935cfb768619f7074259a59d7d152c727d653fca88ff28323bec1c61d6b575ea84897a5c9f1e284bfcef5697930e6241d73456a85b9,
  0xb78ab25d4e304569627d0b8acb4765ebabeade991feb7a92a7a0986234ab27e6662d6b4ccff09d4ceab2310e4b93efb83993156a727c4c556c72dcaeacaa28b3,
  0x24ce93410b7c1eb3450d3a29ae7dcbe1323326a582ce1341959ca273492e53129e98a5284b94a7bd58e23ce52de3f509729eac718f4b4b894a5e72c1dd7132aa,
  0xf4f56b99a83a7c4c4972c5ae43a3e4f0b103aca5e334ad7c9e20f5a6ac4cd3b43bcb3939a73d948769aa72ab4c52067c9ca3e5122c97f394ff5098a3ed67566c,
  0x9f50adcc3728779da95668a134c7d9a69f52895284ef40c81acc2eb04a562cf4779333bdea207597e8b7bf5094cd8e2ac2b6129ca66ef728839af591fb4f09cb,
  0x293551aa62b0aaad9c719decd1dea6ccc66d444aab258942669aa62877b94fdb0ca457436e1495bf4e34a8a727c59956ef0
      ]) (by decide +kernel))
     )
    )
   )
   (br 127
    (br 79
     (chk 9 3 2 2 4 17 (p512 [
  0xeee6b1854a0cf5448c92ad827f958cd4453d066c654e58e3ea523e5385190946c14c606146b9c3481a1acd2fe1623e7a9f620cfb3d53321122ad9f685c35a727,
  0x34fb8fb4c499de5794e454559fc2fd828aa64a58af41a8649bbc426ae8888328d332129e7641cb0a82a91f42433bb193b49a8c2be1b437d90918ab0aee1594b5,
  0x4bd828ac346a9da3d4e38a9f73990881d354152486c8486cf428475a5bb632355034362215ad515a33bb54104a46cf44bd53768ed456829ec843f9094862a3ec,
  0x1c6415156a8f543552992b6a9953a5c24ed2960f5416c6a941bed5f211525f8f9869423d5c62b6819f50935d0d9e94b2c50d98898a2ad53b4fb15a43aaeb5bd4,
  0x519324abb18b751d2f7c8719f2a8cbd39989411f3394bd823054b4262255c6b20e8a91541e827d1f28aa0e2fd829928a83983091514ef0649bed464ad3b28d57,
  0x9306060c18299b4d42d450b747ea6858ef411c62c4c18195a5361aa313b869c695abc8195e40ebabbcf61250dda58cc111a31b37870894559a58a7a6753c6431,
  0x8df2287098691528aa49566121260915425121fc6756bb4a2a725153954ec2b8d044d953234fe1b8675fc8d56a9ca9a9a55e82469da18a33c54f953cf6071f07,
  0x10940c3ca12868b76498282903414f12fd46142f9578a08c581b066315053b8d0981a1a578632acc11574f42484abe560fd60c5663110c53361250e2a306725
     ]) (by decide +kernel))
     (br 149
      (chk 9 5 3 3 5 16 (p512 [
  0xd9e8cd3d43299b1938c7694a62a0a54d5f0920a7ec447f2428c9072a2851dd091d8bf4f4af304cfb1c343d5193f682a6c0c21b0733e4271a064490d88aa54f27,
  0x4c90bb486c2486932eb678449fc62a96ef15234adc41b3d560bc0dd2a77a4ce310671bad7e44505434525fa82c255e294d558490a12426825aebf6338c3fc0d4,
  0xe29c84a850528e9195d3b68b4d8694140c579823069a9ec148cbb482a32a8b3672eb23250860bb509264a110d3bd26b1132a94787f20ec3aa284c34a0aa56e2,
  0xbe44688e5b95641509434fe18f0e60c1f1fd37231217c8d743646a953c0c216120a5a9e0705212ed14e84881a9e9b458c8af4644ca13453b6421ab0941454a9e,
  0xa88a322ae16c147885d04630de992230910ba090b4ca128f6b88489ee3123318edc19567f07371e1d6e4455130e3154d5a47d33a944099282b04899215594284,
  0x51922290a1a9925290921869618890d3c632a714e1023ca9d471fc8f0a553993424ae5b9cea654d074b07faa9420c5c295277285562c442562f91b4892e54d20,
  0x41
      ]) (by decide +kernel))
      (br 156
       (chk 8 3 2 2 4 16 (p512 [
  0xa9aa8ca2a4cd0459ce34a9f218c7733992a7579030f54aa82b5a7a7791594d9c2b482a068a90a334a965515df7d0ee77addda5243ed2383a26ad0e38fc659b21,
  0x74b19a63eadc518deb914e7d897db54ac11f6aec9dea28c99146548d3266faaed8c4ca825b94e9d6a92740c9190349d3a5557d60d760a264575f7053551506f7,
  0x5e234ed3e58315053abdfa8a9d6099579525bc55273c49d3e457ca5decd14e6b919a69d660d19919198a8a729a76bd4b960c14504a74689929e7a24703464d32,
  0xc0d4f7e90388a333d1ad3f5453bcf581a32ed206519527c88cc0e9e2a54e2558353d3d29c5ca7aeb1f2a3338a0aa4ed1fc4c962f9698a71eb411723d5329ebbd,
  0x2071917257819d4f192272981a4ef5226594f553a9e15da0c8d2947df2fd1f64451f464eb818fd7cd1491889
       ]) (by decide +kernel))
       (br 144
        (chk 9 4 2 1 5 19 (p512 [
  0x7264fb86a2a21b4b34c4ac567a03a5bd54519a66793b34d1f426c73d0a3a59a654a4f4556953296519a6fb49d4f127a99a6994188aa974f42606294a9c0daf11,
  0x4652d16c61a671bd4cd3b50da390d3ec7792b414a4f9aa91543482a2a144ef4347dae8ebb29046292a56d1457a96759debf1234561a98aa59226caba8daf2f12,
  0xa9abb2457a963acaf569a61d6698e3649076b53c9ed060e81d1cad88fc0d3d34e123bd03a7889a8d2356cd3a088176b5c768f1818bf2dda6314aec347abb475a,
  0xc36aaad13a0defb52e1a2543bd5a4cb167aa0837932958a88aa35051de82aa76518b09081c563e718a33bd7f4123e98a829915a4c55b34d6e5f9f4415154ca82,
  0x667d5ca92e277a07231ea62a0e768c53d5ab41a2941296579de89a06f53343baae50457be5036a94b2bceb3bd0362cf455d7fbe96355e52326b5866e4d2b07a9,
  0xd11b0d6294158d295fd831ea988edbfac69e99a86d947a87db2ada1c681d8e7ac5ab8bfac7652ca576c6b8a630d10346507a0883abc9d538af40cd34ccf5aa2b,
  0x51c8caf34d4b0ee48d4b77c1c41e4628cd33acefa0b542c4a3296bf2be0f5311555a9691c0c52d134c6ca2a76586a7a2fcf16159a1bc3791b3
        ]) (by decide +kernel))
        (br 84
         (chk 7 3 2 2 5 13 (p512 [
  0x286c0c245f2a0a62324ad43481a9e4640ceb5063e47df74522a61d6b08f2be8683bee1a3f60615e98aa24ec354f270a758cfd86898c0e9e7dc449394129e0705,
  0x2267ed2ca78de4c8a3a65ea0eb2be7b63778af868eb1f2af53c54a094f698f51ea9d546623f51558e5
         ]) (by decide +kernel))
         (br 129
          (chk 9 4 2 2 4 19 (p512 [
  0x6a223e6267f3b87d3ac94a4627b194a6ba888ed848c9a299c3e4c5224ce759fd0247d0d3d4869eaa32c6b8ac2b10ab568f12aceecd0c134c14b09d6a6cf64ea7,
  0x82a98a562956c90c9a4932275e219cf1a291aad0917c992569094486f759fca5aa25454ba7a8a84c452a20ac14242358a988d650cfd899454262246646670eb8,
  0x8f559bc51a12829362445cc150927b111224455a62972d5978d53066ac263242c8acbd194454b98d3c5b98a1b982314ad3f887284ab132529615892360b5c2ba,
  0x98a644ca8e849da3e46490ec1568fd1da8d4154a1e27715aaa992235054250b60a1d461af0b60c60e0ac14783be140cea3aab4d3f70a4653155f368716219d06,
  0xb0955d04409c6286c120aeb1634586945143053d6821a62c60a7d44cd54367a4be2215658a0c6d0ab91a445bb262a5e5511de93a3e899e2ed5042dd9234d0715,
  0x93062a23f4735e0a47cef23eb70c12e62a7ea0a5be1c858832b8ddda09150a32b7142769a66aab482b5c5bb248aa0ac184841c54cd4f4fd22a8fca50515a9ea0,
  0x94ab42c5bb245b96291419454c49890e9ec4cb8c549788f3bc6f29a38ab1fcb716e899824386e770892950e3fa555aed192509fa3f46e3d6622546d30eb71aab,
  0x4d3263288c144e95a5890d558ad434c22c491aaca6a3c6f4518718a86a456e588f92c5ae2dcab23250b350d34d5b3d25ec39564246d3d4fd455293c52223eb92,
  0x454c50ee568de530d33456b546b99b1916335e1b49142558a99374d55e1a2b5ab551
          ]) (by decide +kernel))
          (chk 9 5 3 3 4 18 (p512 [
  0x1aa2ab457afd0e1b48ca1aad2fd26cd1c67dac691a82788e348cbea12b2919a0d8d2248d4121294a47552337138d5a584b2a8291a33632c3731eae364cf5df27,
  0x450916278956595467d96191d545e68288d8c55b242c522648fb4ed5e0dc39d0d56425474b20e1aca19cc677689143464cc5114c8ed505152c612bf11e3ac912,
  0x671d6cd20e75cf46795e7d87f5393234ca32fc99424ea2fcfb2ad9a955687742c65246859095190939afc5395b33ce642547430ee4c9425697e07673539f5924,
  0x83aa610d021465c944eb3b8919d7670c12ae965f8c14ca0441c7543956950eeb3cf4a893acd28453982466a641cfbbd8b18ad8d223acc115e589d642546526c7,
  0xb5511fa49199eab45263e3b91f77a32831da4c94d26494d8d1948877ca531a3c561a42455e470d3e47ccc48c94d27b232871f86ab43bcf98ad1cc9a2bac2fece,
  0x894377a655e35d134a415c9351491a5e6a98d5310a7784c35a7570a08cd31507552c657d1e2a58caf18b093ee7a4f42fcf148c84a0e7a62c55f2254d52528fa7,
  0x1b0950cf13be963bd2f42d41265494c4f13e47cc8e8a3bc7193d56a0e23ebf50e1a4f54545485a3f5577c24314cd456122b48faf66f7cd042855a64a5e3e62a7,
  0x837a9194a4182ed408da2fc9317f234ed2a6a8af2fd5a3bc244abee1ad305597f2954cb14bd198690d6aa0a5acc135d092a685bbc24d2a779234c5330d8a8f92,
  0xa130d276f99785352f86a2a59cefa1c254f06ea794907162ef454f10578fa52f90f18fbecb390256d9b0ed4246f1f77d0d5f4b13d89a527e963918fd988529f4,
  0x2f30d3bc9d9531d84cc8d43778f9264ed1db2986c544561a779153be3250c98
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 117
     (br 73
      (chk 7 2 1 1 3 13 (p512 [
  0x9584424f99ea1b2b12b82ce62628e9dc6c89ce64246c54973138a82765664c15098cb3c286568d8fb18a67c26520fb94a8a98c35210a184c6c7db3484c6676ef,
  0x3fd7e5690c1451d2e29d2b16e25c6f3ed66959febf0720a18d7b4f456c9d2920a46e7a94cae1a3e4a3c6d2
      ]) (by decide +kernel))
      (br 103
       (chk 9 3 2 2 4 16 (p512 [
  0x145ba8612285327f14f27899de28a94d5c3fc4cef918259de6623c72d35862ae9b2bcc320b271098abbd062464ec14ef1868d94584a268f3c45360a90c36332b,
  0x79056a94a15e5294f05608a2c153bb087121a82adc82abd4221a979de16ee59dc255a2c299b94585cb0964891a5e89a36e59cc6421263264a99dc94a2a9ca9c4,
  0xf93551b90933829059c98b139b5cbd5f25e908919cd4e7b1311a769e24a521162b997e8328e75868835c947988f1186998e589be489a1b092967a3960b152a67,
  0xd3283abc3447ece8d8e555523ac852dca4eddf1f1931ba2848d5b1b4be421ca6ac36522c677a671f1de86c6d219ec248daa691860b94c9949472ce8dbe66225c,
  0xe8615a72d0d231ca56ccc9e1da99b94ef147419cb1f3eeda4cc47d363ed233b4f956d0c8295a9d8b7a3c6f5e48cf93954e48d27252ef47c46df2ad2ce3b92748,
  0x5cc84569ca908e5a4899b0d6b3e
       ]) (by decide +kernel))
       (br 157
        (chk 6 4 2 2 4 11 (p512 [
  0xebf25ca329c8ca929595b45682395322cc59aba77907b5a661a2648ca372f354ad9c7418295158cb31671b48cef17e77a476f38e1250c5096671c1c54c8d4eb7,
  0x1c6319d
        ]) (by decide +kernel))
        (br 151
         (chk 8 3 2 2 4 15 (p512 [
  0x6a7230e56c98a9131cd1b226b756cf4b7ab62c739839e257459dbc47e923967aa12ba75848bf2dd0541c84bbc56d6e77a0eb3a090716e83d6c95b8c59c7d8719,
  0x49f68192b3344ba4295c560ec32269185fc6d236485ba73139485f94a8395ee54146095ec50c989adc59e3ec384967206c357462c242de9a828ef41e8261b94a,
  0xaec546495b091a7398992b2db133bc89c24ed8dadc84881abb15778f939489d04ef40d095b90533484b95213bc82a1295ac6779bc8aa0a84add7f230af958c58,
  0x848e52b6268d8e554e0e4251577afc5b5726290750503425de2bac52e5c62a6e519271c0e623245699b6b16d83a061bd73413b477c26424ad295a5574c47caae,
  0x3b5294854d33489ab43962a454f1a09f2485f648515849158dbbc84871c860eaf143
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 14 (p512 [
  0x3ca7829dc585578a886b945894e29c763ba1c6382d4c848e551e862dd51456ae4552171a621f2878fd9cc7ac620c4da9eae4569b2b0589225baa73386bbd7f23,
  0x39534a69e52e6f778e51944a94c8498d391152bd0ea6881a1e82869f6ef30c8c8893f8ce569363ec8d2848130ca9b3a9e3e0a18290287282618ad395f255ca31,
  0xc2c51b86a26435152828a9fc8690d4c9f6af14a5855e9724246e1a7c8958aa6c2862a14278c551999a1a39499c3532b71ca2be81a6e661f31546682435f61cb,
  0x97e938bf478b92ce83197690d0fb86a3226690c35194555f070a9c3476a1a57cae0ebf9490d1ddf21427d89ea85193ed5eb3076d06136728e9997772a33038fb,
  0x303272b3454e5768af57c64bbc72afe132915b47ade2dc9715390a1a67e56af838e5464419924acc95452b0711f1b5f92b2364555f0712b49c81839ca90afc86,
  0x5a3e4e232e52c57f051139595a72be45fa3686bbc4ce1a5067a1dea125cd3242bfa38ef0e55f91ea720e778fa57ccea63951554cc61274556348993073e6d619,
  0x8ca2a95c1d132beb312b2fc5f99a57c551383d1c95a662667558848566e52bf2ba08b5a275f10db
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 125
      (br 144
       (chk 8 3 2 1 4 17 (p512 [
  0xb35d5b33caf46dea40ce559d3b336ca40c829ea3d6076d434cdaa8c340d1f1da6699256d64869ea66aa477d0e8a2d75542503506ba3e4d72c44c6f67ca7da72f,
  0x922cd5f238d8414ed288761da6d57d5dac90d254a52b5522c686af998a744c82a1b110f5a5d0d2ecf15ea99ae519a60534b34d3e21a829eb27a1cec6ba0e8694,
  0x7c47e227ca5230aed334aa91b46c351191bbca1893b0d7f5bd5f838a5c463e77dac5ee0e20cd74e5624163e173053d482be69622256d644f90d88d7cf90c32cc,
  0x544c82c451b2a7430819fca757e4620aa5866a0d4cf94fc1c545410ce0e49cb1236598fe6f35e461632746d5f54d8657cf948d1b2732755abc82a728895ba9c,
  0x28d4f27c40ebabeb0b
       ]) (by decide +kernel))
       (br 152
        (chk 7 2 1 1 3 17 (p512 [
  0xecd1513be06a59398894d29b0d3d6372f1123f47ec4c7c8fd534f981ab511538ed1ccfd67c7c818b329cc38390d7788fc44f9a5877c0d4b236ccc44d347e5f45,
  0xda261b5dab113e15591a5288d3c21cfea721a9f46eb3071f20d57ca235944e36cf094bb4e5436b2ef0c312ecf899de33e3627ccf88a0e93d2c217273fabe435d,
  0x20693c34b0c4491c6c31a06394ed47abf1315949e1a8
        ]) (by decide +kernel))
        (br 141
         (chk 8 3 2 1 4 12 (p512 [
  0xe166af3bc2c46f2addf835067a2ce0e09e48a7ab316661aac59abd9f2328a86a7acda72226a7acc9f21ac321a7367875424ef4450d6b8f90ad869f2cf35d5f2f,
  0x3b5c44541acbbc34882d14b14f61a61c4fa4856c35f25146153d86c15111852b61a9cbe4ef3f84f549869f29cc142cc455ecf29a14556c35de52456a22ef35d5,
  0x18c4b272672b649a8ec323e49d1f1f286d7d86af0ce4f50527a9cb95492930da
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 18 (p512 [
  0x1a5f3d0a14490356882a9697b955e5352f7793b30d2f9ec268a1e34b88856bb4c51e3131e2ef42caf2465261689bf457c46724cc82a96f92a4999da7eabd9f1f,
  0x272a341729f2af1031612450247ced3e40cef14f6332556414cd585863265f099e92724e1a6a5b94fd84abc62881c9d4b192419e8a93e4e556a9e5240c64dca8,
  0x2985bbc81903a599e35e164e4cf898ef4353d0ef8199bccace435a74516981ce62230c88a12974e428b0d43bbe472f1335469a2c3034ce0a30c81a7d473244cd,
  0xe66d75786bade7f043c364e6babd4e0a91069742666a28ff0d67c8c505ca4999a1275694552f06b6d349492324ea5ca55b4386a7233c4f607234e50988872a1b,
  0x7182ab4ed5f0d1da9cc4c6ba1b1114b57b3e7b2910b2066f30e9e30d271875f0c3819bdae54c54959a9ccc9e8b11824b9dcbb95661b96ce2c27f42d672705759,
  0xcd4ba9be46310b7c89386b04226438ec6372a947ac0dae15f0d057b1f2734e1a81d660e43415ead8690d89962acccd4b21aa5acd9e1aee514da492e7c9278392,
  0x55b2bd0d2cd0782d7c48b1e53458cf5ae12269a7d5e18a951e50541c84aad0b72886a0a9f1094153eafabd673b21a435869d8b38590b49c57aa70d1a6af95e4,
  0x13313382a27393d4a6c2457c34435096b95f4913d82a068690d4160e43456e1a84c2c82dad5ec3072b
         ]) (by decide +kernel))
        )
       )
      )
      (br 119
       (br 153
        (chk 9 4 3 2 4 16 (p512 [
  0xf2310341d6e48519455032731f26d611074352e8d82395b19df4cd59d4619d7e6f107beace4bb3c7291b8ca728aa1ab79191f28c43539838d7516c323425f33d,
  0x8d9e122a3d54acab74522a2b4c93968b1b10b7aa1a554e519ca1337068a8f5456834d306b39294660f615f9035351519af92067c8f940cdf450e546cde4cc356,
  0x5d1079499b4d2aa98a36a6c34818ad2c59aacd145192228d725492e6396748583154d89b56458a3e42dda4553228e1a8757894d650d1824095a2b4c1378ad4ba,
  0xa6aaa4c5ca668a6984e58a88a9827d868c72baa6a36f11ab191722e50e56a84de2e4b09e49c90d4555d90ab2c10b92b50e9d4b898bd4f917d3360f2125259ec3,
  0xec112e518ed45543094ad9f291190f28cafce51cb67566169094115ebf4e483c652176857c1ce53e49333e521f294d343ba07071154852983abc81d0e1b471ae,
  0xdc551f4244d95ab1c346acad42f919a2131543542ac9e225c93649093057e53486a2a72d4c09c752a6d69cc1c6497e8ccad6e2169728c85b94436ce7c8e5408e,
  0xadc8a9e2232ed3d4f1a091b46483ab484d548ccac3b633396690d465651db1521257d5457cad7e5045fc24c1396ce28b09acc2c456a60de36434c52c4f215e8,
  0x5a56b54e122fd59839159
        ]) (by decide +kernel))
        (br 132
         (chk 9 3 2 2 5 19 (p512 [
  0x2d5e8db944e9da86aaac79d863ced0b45657450a4d355d455ca4348aabab7628e550d154ae8a1cb5d46d4153431476a1d153d648a332632236639476350d7f2f,
  0xc627dcb1b15ea5aae8d92752d1b64b167652c76a7c8aafc57a36c988cf45694d85abe7c8c9b18a6c2d5f8fa422428dab4c5a0a324341f2c5436976315f551574,
  0xa0b950ba4afc9595d1ae95c54e5858a6c3677192563e52ba999e38d6b4accf948a0a428cc0caf15f2baf96312a49d1f8699b5523e2ae825753ee519a72a432b2,
  0xa0893d06563b476a1a3b49538d064359241cb142d3a6299a40ced56d5476b5c76cae52a124e8aa1a2bb0d9089dc9c50cad0b948e524e90a36ad33515a08ed107,
  0x494a5d211b489628c54ab951524e8d858c854d2af299d8b781c344349da16a5a5487a9a224ee42554aeb954da0b24336768d9ca42e2a395151cb1f16f76a2b27,
  0xa5963552149524e50546a1a4227
         ]) (by decide +kernel))
         (br 160
          (chk 8 4 2 1 4 14 (p512 [
  0xa334f529ab095a5859a6aa73234a4e581c642862a8da3222b1b1818d91576933915f88ac0e5e3d6b23d45b9cb6d0e52b74591df6421ea629cb2118b294567b07,
  0xc881a471515740e2ac13792f4f49eb05db292c68f84f63659e724e51b5bc8c46e468a8b93cacc7699291afac181c841ae36c6cc120e2a7289898e2fd5f15395d,
  0xa397c2c234ab9184b957231f572246978cd4cd5543032461825c94f5752e53d572381cf460872cbcab28e63a363b5aeaac2e2a46df293cc4262e5314f58a9e27,
  0x57a3666c8d1f3d418b618d91b5ec8daf6
          ]) (by decide +kernel))
          (chk 9 3 2 1 5 21 (p512 [
  0xccf4b7d1441e8e446f6b69c697876c8d9b212f2859ae4851152ca5a8a4fc18e3abcc5192224bd235092129690aaca3a85da54d0b2432312f9898aa14cc56074f,
  0x168da4c8592f9ca5242d1b7897e918abc2dea7d25e98a22237318388dc2d1178a662a48c7a8c746d8a9ec548da9b3127a7a862c6c978a87f859f5f23b54d12f9,
  0x94ce446c7325d1131d2986c8526ed24ea2a723b5395161633d393d50b948e54458342d57988a28c766646a5a3707908b4a72e51cb0b3d63246d1141c46e16b32,
  0x93f432869789ca34ab46e4624697a354a48d2f948b1cbd394bc0c4d88d27ca2c8c91afe1b1190841e764ed1588c9c446b266a7b1b1318da2a2fe2295d1446e16,
  0x67a093112dcf510e98c2c59d3daa8b3ae62a98c8cc916149d594f5ca4e9ea40cc983ca49789198e0e7ac66724eca2a5f2320c55d2f31ad694acd270234551a97,
  0x5867c6d27ac8acc6d272df231d91b33cb340e8648d7f0d147b192f51d8315103a5a462e50b434ad5fc468a2cc2de3693c344be07292ae93d742b6b25fd148dc4,
  0x31b399b23524a4aba88a0f3b93855d2c55dcaa3a4769091b954781a0e306571515746aa633d238a9535ded327256978608ee56c0d2386a335d9488de0d5749ca,
  0x44696acaacc924652d2f27d0b35d42454e527d5652d6555d93318d94355d1b12f51e2aa1324a3c7ca5a37112bb2311b88aaeaea2b4d81891c369246d0740cb19,
  0x8a8abc85119dc9c524a492f48c8e1a9ca56247035b4f990885a470328d27246226424be62c12167ca42af3962b5d46c50e628c891c65555789f445554c52e454,
  0x1392228a9ca444f99cb1c8aabc21ac72be3f21272908e357cac55e5ea321a
          ]) (by decide +kernel))
         )
        )
       )
       (br 143
        (br 113
         (chk 7 3 2 2 4 13 (p512 [
  0xa2aca9c550518c579522bca93555aa39339c836a8522b72c6bf9ebe44f62a7ea1240c1b54da0c14fd0a52dd8b1517f5bccc4cd6e5fa773d7c8af06d57cf5869f,
  0xa9a470540c99bf45b56135498bf47ea46aa3f68e3f6724255a2d7574cd471427ece45797ead1578ac169
         ]) (by decide +kernel))
         (br 105
          (chk 7 4 2 1 5 11 (p512 [
  0xb8a731d39a0bb556455212b290a7b411425b84b729e32f4fc0cbd9ae899492a681a1ac1ace89bb5565f8e50ed3f61298a32950ad465dab11fabf2325fc353f0b,
  0x84bb4fd1fac798eab25e4bdda3959320c97a08ed0ff471ca9e95b2f48d4e07e2ba462458e5
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 18 (p512 [
  0xe8a0b94fd81a37512aa3b61a7ea0a394fd948b6b9633571fa3b626819623b60b276b97e4c509236fd49cf16781bbb5091e2cfa28b59caf93c48cbb481bf6730b,
  0xb725e664fa82d707e255564f84abb4f9a38339ae952a646a7192395daa08e53c523324de16eed334c53954f2f56c0c43882d050d4653ea38ed3f47ed6486d6c7,
  0x2f9e8a0a7a14b5f51d235b95351d4f0528ab8bc54d4a63227af9295192827295329119a0a534d13e0d93d51683471f24fd4c7c9fa72941424e54dc8c7ca4610e,
  0x153c15154fd4c535da6b8fd3e5151db395354ea0d1ca89879c87cb0cf13f4edb184698699a9e8b2321207350c2523729e2769411053c56ea3a724fbe54d48d4f,
  0x2cc461b16c32f20a8a8a13149d4690530a7ec34a29db311e2c54d86191aa14c4d744c8d4e4145eeae7ea52a0b0a5be9ab714255d332acf15b8a11e2b72ad4e0c,
  0xe14172a4f61534415865b8c9244b711260a7dda788811cab72adf353242485f24c50d262f127349769293e58658539a0d1c7891598941194f129aa2d248a9927,
  0x9d3c4e55c8c9274e598d0428b5f82ac2a98b921361a084ea72fd3c4c39194b72ccd6e2822953644b94fd282729faa3aa60cb0561be472a83290f93c53644c8da,
  0x3919a26c89769faab918316fe72be405e4dd865e26d274fbb46299a9792144a1a224979caa1435da6f13e20a9b7293121b051664fa85dac32a69389b54d27a48,
  0x414a130e4e4b95330d3ba59fd3308751d5691b1c5c9664d89120c7cccc534ed50cfdaad4c335db47558ed3f47cbc43e5565494252a253e3b427a0c59a447ea2b,
  0x47a9a8633ef62a6cf30e4e972766190d
          ]) (by decide +kernel))
         )
        )
        (br 113
         (chk 9 3 1 1 4 16 (p512 [
  0x5681c6d23a68c53d4fa3c49f3267ab741e2a1aaf93d4ab93eb19924f4f195c5434e2a4c4f58dd157e3348a9635b869be6da3d6368394566a7c7aab4aeb26432f,
  0x217c92b8a8f53f6631b5fa7c18f134460a7aa5655cd34468a0a36393d1f3055ba631318b11818c53d4a4a5620af9a0adcc38d8aeabcc118a7ace446cdf2b2262,
  0xb94c51b8889dc155b4c51590842deb034251b8c854a129c8a198be51513d5149d2b4cd455e321121a3c0c18f5351e431126653c660e5ec870ad88a32d31fa425,
  0xa437b1dcc70f563a43398d85fc9c37b1c5f98ea922a2dc6f638c769c4c30ebf1b2168dbe6565bcab42e067f0af4c6163f4285f25c9eb051317e9eab1262cd8d8,
  0xc618f9508deaf8dcac8491b6395685c0c698a1859574a5131aa98dee0e1eabf0ad2a56f079087ac54cd48cf91265ba0c42ede3e532af913a794f391fb6363831,
  0x1afe2a4c56331d4729a83ce636f9123638a7264c313920e7a82be55e1eabf4e4c9898c918a9ddec69b1e3721126699590a912a9369afcc715e6f85863a227caf,
  0x2643bd52241afc48a72244bda52af859063c4fd4cc8dcc499ca523a49bc56a8a82863bf55f9c9059e87ab1c59d3391abc7eafe5229ec71aaa29e2bf988af2164,
  0xfd1fb0b3d47ac6c99a362
         ]) (by decide +kernel))
         (br 141
          (br 95
           (chk 6 8 4 0 0 12 0x41486a0a5b8a6a8521436be67cad3b28e999410f2c349d469f282c71cb23098c1d3e324a6a8733868f56391941e8f0b (by decide +kernel))
           (chk 9 4 2 2 5 18 (p512 [
  0xc4769caa11478990ed397a4eb729e30e22d78189f0fd5c95258c0c3b5870d0d3869ae34e323f4e5a08ed84b1c4350969abc72a1acf8594116e7aa1ac733df28f,
  0x69512a2c2ab2a1bb4c099ec33f47aa1a1b94178d243c96d244d3a399e524f59c93933d5af985abc6785cbb5ca1a6ed4261a5498e0bd4107d21ddb2f2be45498b,
  0xea48c5161a31642f91f291bf6661f323848f93f48286f789fb47a0882b3ca6905868d533692f90f2a7bd586424f1212f91f30d9d8ac9e59727aa5947b7ab23b7,
  0x8f94253ea7cee0e4ee264c5191ea8c9ae41e1aed425331fa1266d41dda33505999814ca137f8582dcf26ad477abb4f920686919a0a130b28e7a9af1397b1c3c9,
  0x61fb05679fe2610d2dd211cdda78a1c9b28e5ed7282435da4c9193d50d378af9faed5042adeb4f0ed7a909869bcfe3b5413594f2cc4d849a4705096d3afadc72,
  0xccc45195a649ca7ec34a4c659f0b105b782e69e9f0e5619fb11a387a9fe46293311db0d149988ed86a1c2749cbb5ca7a94986c1476b0252a92b1859330894f58,
  0x53e28c7c9e264acc3c4ed395663c55f39adc1bd097c8f94250d49d46425669f9dc1c3160a4154230c7f869414650d27286d65ca4c50516260d46a5a49150fd7,
  0x6e142cf23433d2651932998cf0520a3f5da4147cccc40d6256966ed33d1c4560a1270520a50be4cec3159a3a7a61949484e53f4499fca8a8e0a284a4c15217cd,
  0x518b330c86a663b96661c1486a625691af93985be064f21a1de6659a12cf096498fd1bc90a2b03b78fd3e612167410c65999f47769fc91af74f1325890391b4d,
  0x9ec24ed3c43ccc498c5465ddaf5294769ea1fd47b29159ec4c4f882a7a7f464f5b7c9c768fd3b6465ed361670551d2620aafa8f7b48c829f2b3
           ]) (by decide +kernel))
          )
          (br 145
           (br 95
            (chk 6 3 2 2 3 11 (p512 [
  0x7ecac5bb4ced4256f2a663c87579a75728276c9c7a9aa829da33cb772a4333083b7886a352b7ea4299b1c53666618d376947555fa3b58e9594741df30b
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 16 (p512 [
  0x190da9c14a79e321ab8a9272548e5484952a54753999099582664f5195e93a5ef518141d4d99986789837ec344c9fab33272b8590d29ef53b4d71ea6ba5e26cf,
  0xc6b7936c714a7287f56884b9472a82f52d8f9598378f25b6190d3d4849bd370344cd75bcbc768ee585663947f15e2bd676310c78a92909eaa3938b3146a9d645,
  0x1fe57450a285b4d09579052569cd351509cc1cde43d1483a1a28b0d48be45544ea0f0d3aa3229e56ed139839f2e56390b34ca358dae4ac54e9e8494e43b4d6f2,
  0xd199c8f54f6c286933abd7c2b4818184190d3357c2d136b9bc434e5514f581ade0f27f26ca537a166183c536619bc768cd3b68a873d47ab4d4e1eb213b53d3c4,
  0xfc354d39486bb52221afd3b43f69e57b94789da72a4506958b0aaa628a760d21c7abd139c8b310c29cb35892ebec78383314e5994aaad5c8aaab612128c8c34c,
  0x34c557abf5718c21c9b3fa721fd6e4252115a7f3f4849da61d7d2f0314e1fc30ebe5ba5ca7818a09865394130ca7b7a9f6357acc10d6357cac5b96651b1e5783,
  0x3ca39da53acc53cad863d4994354142495b0c43a8e49daf0518e868d3a3a566bac463b0ea79dacd85abc29a873f519afa9e1697ca5c26c531ad52af20a5386ac,
  0x3b1e272c9e0e5590e8995f6b9094350341e16c7067b0ab2288771f286d4d621fb59484769facd848771527ea8f7f18daf21a7e9e2c72c72b5b93355d4f484a3e,
  0x49d058594f424c34ac51a4f13afb5c29d09504c3b78b320c996b82ce9e2cc81dbe8239613274ec7c8b3a796314e29d676fa08f93f61287838b357d5789adc20d,
  0x1532a658c84acc3c9fb032e69eb788d20669a4431ab54e8714d55dea958f560d57
            ]) (by decide +kernel))
           )
           (br 140
            (chk 8 4 2 1 4 15 (p512 [
  0x9095c54c776a0ed326695b3e166bbc4bba7a1094f98653c1453a66a0ca4849870b6b8d7216be8a730dae2756f0522699ca5ea838c3107668ea9f4a46f42de303,
  0x67054bccd9cc2c14397b5cbf30ccf0e54ad9e639af331334ad9e6bce616f515a28a62c44c74a66659a262cd47434a5cbe9212e57c34c79da4218eaf2749ca8b4,
  0x15679152ccc749911455294145f8a15793e33b94c7998e589c1c97886a571555da62c66629aa4abe0e25656b4d7e2774d4c4528496bc2458a0b333358e16f63a,
  0x82b952b484a694b84a4e5f857d2d
            ]) (by decide +kernel))
            (br 144
             (chk 8 3 2 2 3 15 (p512 [
  0xf818f91417cce478c453e9db4c7c96b3c4f95b862a1b632cc78b1c7cb4e561a6b71f2869314351534d6e3360e9f0a7a82f183966609da7cab48aa0ec9819af2f,
  0x61c1d5778d7cde3c47898e83939414c750e8ef90926a99a59c453f0309d3f898a8682860c454386b1e065797e67bb41f2bf0899e8a7426524ce22b7839832ad4,
  0xcf51ca3a7d3916d5bcac5b97d2b5135fa57297a9ca3346199ef152ca0a0abeccd1314672a56bf7cc1c828832bad741df264883a62b778861d3c35cc32adf2838,
  0x9cb3c4ebc46698e578b716f6319c66a766652cc712e5b6b29cccc4ec4e222573d948
             ]) (by decide +kernel))
             (br 149
              (chk 9 3 2 2 5 16 (p512 [
  0x18c397c2d5ecf0f16796e7e8c32a4e52dcfd398435f2b7698162b0bb676936390d3e55e2dc5bb4cc72be6651d271fcc70fe9324e2b8f122aed86a26d333e16bf,
  0xa69f21a7aa260ff0369942b763cbc414c92de0e2d707454d7788a7c2d057a8f14cc99cf5290d5b59ea99c5453987114247c9e24cd2758850a1b334260a2a559c,
  0x729093b5293e62aa120e89a222a62ac95b88f27c0ff1358cc63e47c9ea7f839ae4fadda621357186a094e18da6a5a1307579033d4a9284f11fcaf0a921a5b818,
  0xcc585a0ef511585899c2d5e53484c5458a0ac14f90794c3481c4efe45513a7894a670d424414d35b94e4250d4f8df07afb1c29c259fd366187f3d50d10776a1a,
  0x8f98487cccc7f28e69a4f8f5b854ccc94c5527618a8b0e224ccb5a8269bc4f929a3f62a868b36bc14b5e0c55de27eb3616af16669a0e3f4b71155098a9f081a3,
  0x3afc1c4168e7c909434c1b0c88d1ebe4448ad1d5f4269e4352759d1560c86a2aa4c1486a2ab118630705565118192969d3e1624eabb0cab24d3389b5c8aad6a0,
  0x99d7c2789ea1a8ad1e061fcc92229f0b74ecb30e6a716e4fdacff2716289926d
              ]) (by decide +kernel))
              (br 151
               (chk 8 4 2 2 5 18 (p512 [
  0x5f33989b5c5fa26434a598f3b44de23b49f1ca3253e618ad76d4456b348690e98a26c70c383869d15691b5da8490d10983a1d0572ade064e5ae1a70d40e1711,
  0xe2cd92870f5a8aae51ee6bd95183adc7aa7a2bb039491598ce626d30a113136b4d57282af8aa1231c85af6d31a6c12bab095a34d059e91576c245b4265cb5d5,
  0xb70d6618a15385393d6ec98197e67c4c29d6e83a1640c549e257bd42e4f53c50f071da86a0ebf1ea3b43b20e869d4c98193e9dade2a2fc244e54258e4548acf6,
  0x56ec931d058184c509a590d3c4c757c1e761ea63c0e87152825b86f30ca38a143a5ca38f148b1c4e8aed1d393a863569512a3474e4555da750d53fab54251e0a,
  0x1428398f0320686a0f0b166436ae6183ea125354172c1cf90ea07326e963d6c76f2a
               ]) (by decide +kernel))
               (br 152
                (chk 8 3 1 1 4 15 (p512 [
  0xd9867fb790d2de4794693bf533af8a098e72c1d7e2169dbf47e86bd9c77998fef967c4c435a62670d172c7838c734c5161b0b7e889b1c76a16bfb4c4fb260711,
  0x1e52a78cd20e9cdc483d04266d7b399b0b0b152c69b1d07b7ca62b032165b8e53e47cc0c76932d3448994d8e540c53b1c7726c434639ae9985956538699e2d79,
  0x661ae86d9d83139699aec1638769ae5bd5a64c342c2f53c4fd0ff074fa72c7938649af332ccd33c499b1e5219f337cc2c3d47eb5e163b50b16e2ba99b5e176f4,
  0x2798ebf99ca4948c752e76698a094b9dbb5ca33ea71504fb4d4728ea9b06
                ]) (by decide +kernel))
                (chk 9 4 2 1 4 19 (p512 [
  0x383f6670d3e553073957e4247cccd271533e666142648a1579470d15ef99dc1c93872aa727a795e274bfbf440982f90a355b94af998c344d593c6ba84c2d9f29,
  0xf2648f1187593361621ab79dabc4cd098698e4ce0631ca730d3340de24353d44df20ff0327b0d76a860e4243d4fda98c63d476a14cd4093b3f5f210baa9f2916,
  0x1eaf122aa16bb0e060fe25d03ac96249d338688f89b5c818fa89a121a6f599b1e161933b1fa7c9033b5e29d992b729f0b1da52616b190d1135bc0d3d4cd926f1,
  0xe1aa0d243f472bd68217f5311e5776a130b9dc9c56a1a1468f0ab4ab4c62a85f2455e226676c3513282a9876a127cd7c3699941284f122a89b1cdeb721a4b915,
  0xda4c1c3950985b4c20705859055fe26d7a0859aa75f2b6a0aa6848b354d4e9f1093b61a0e6599fd4e54d9fad95eb70f15993e5ccb372aa6cf1ca0caed1da7ea9,
  0xe21a478ff0b54d13099aa70d4fabe53d5f42d86d713e2cdab4cebe5ccad44e22b714e3353f078196f44cb742442d094f96e2dc82a9eb8c2dca8993d44e065bd3,
  0x944cc7f4f9111eae50bf86a7da6c70653e9da7a8e534d8f392662cf3344c32666f12ceac91e89bb483bf61a84d261630d5f435534443d62a3d4fda48f59cc2da,
  0xfc15f69869ca9c8f543486a8e0e51e26cf0e589a8a8a8244f12d661d161a62ccd13888c519e588cf6055a19e699fb59aa8fd64d148395f1528a10b0776a267ab,
  0x31cf13f46f2bc2e5dae510983a070d162818ed8385895f0b40d8ef528f1313e8689f4354716ee583a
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
private theorem c0_sub_4 : ClosedState 218 (0x20000000000000000c0000000011020000000000000000000000000, 0x80408800002e000000000000000000000000000) :=
  (br 121
   (chk 8 4 2 1 4 17 (p512 [
  0xf2a46bc7dfe169a3c652347c4ba0284a4e81545f647d192328f99a9b49d511ab1d568a1b1cd757e273514947cfb35e16849ea4d4894ecad1099d9f75b3ae3321,
  0x988abbdcaa9266252f54047ad762a2834935d018f9018e8fb4f612f9062a84a18c7a4c66122948ca2ac75151d1428ea76023251d7a8bfa87691dc62c04d73d4e,
  0x4989b1c5956dbbad23bebaa483be8e63a77190c78c9f693d7494d26162654f89b9425dea1f440c4d1da493247d1d12e5dc55de4048130c77b2452602a11defb5,
  0x2471d93bbc176818c88490950c64508a5316327ad0eba22d093b47aa332721676ca523253512331da48991ea66aa28ed260231484c64f518250a9e5d94fa8a3b,
  0x33551474a8a3a7dc7cd72527f95d3fec6454ae89b4752ead28eabaee661ea6aa5d3309b1548e962128132e27b094649b5d21349
   ]) (by decide +kernel))
   (br 137
    (chk 8 4 2 1 5 20 (p512 [
  0x21529ad3caaa835d2829ca029920a6996f2ed161766f22d77a0915414d34ca94234919cb05fe4cc1bd7645bfc7fbc5ae5258354cd35bc4e4d7a4a1af139646c7,
  0xcdaea9115ae9f6554c550d3b60bfc8091b869664247d9013ed1e1f680a1cc35cb9445c35ae2b475a4651bec4ba4f0d5f88da4efb34cbf3d55235d0d7fcd4a09e,
  0x72a1286acd16455e2d7060c9c97246a3116ad7d9275a4c1082a028d9c5426097246d5aeb72afc829da849ae4561ab70977d8f542d7e5b878d55151f623e16e52,
  0xc3133728ee59bd44ba3699bec44a02eb27a10e44ae51b23cc12666790ea32b28d8874cd72a121aad7289d4148d98694b9509435663045d9151bd0e61b944051b
    ]) (by decide +kernel))
    (br 127
     (br 84
      (chk 7 3 2 1 3 12 (p512 [
  0xd29ef54d54356be4406821a73b4869e1ea80a9f15a194353e3f4d27aa89434f4f58aa4282856a663e20315202a4b347ccf68220a64a950d3beba0c72735df723,
  0x3d451bbc8fa868d9eb3520a3be23692ba50437a8dde868a331d0d4c9014366b1525226e3e449ea1e2c7a1a9e1eb91225019e90d5093
      ]) (by decide +kernel))
      (br 161
       (chk 7 3 2 2 5 12 (p512 [
  0xcb7a964590149cd763845aff6f52d5e47dd7230aaa46bf295732834bb78b0ad24098ec7350509eac75f94a18ef5284eb588eb52d6e16e6bd2d5a252c73aec6f9,
  0x35e964f2ba88c9c4255e49d4b51845577b7a8f2724f4b60c34b7ac61cc8eb5a9e4355da5876b054d49cd1ad6436df472bb635fb1
       ]) (by decide +kernel))
       (chk 9 5 3 3 4 17 (p512 [
  0xe10e7caec8f9761dd629b176b76b8f93bcabb5d272168f96f4051f35df2849093ee1a7511677a3f45569534551f0d6d9d538abe42ed6f34eceb1c34b1b5e7b23,
  0xbc2ed392e63e414bf808a4d550186b1d3642c93d8cf11f64697f010f5406933915d869dec93b9492a71f296a0a12a2be55d15dc1a3eef1eb2128aa5915aec356,
  0x86ae4b11f286aed0e4e4aaa9282c051f0cb0d6392721a5550dc1aa3672a686c7d5e3d5011aa910cd3b50e21e4ea112250ac48091693a8d7e22c869ea9cd9d013,
  0x4850d1f71fa987da02a535512203154353b9e95334ca0ac6aa9415796ed5508651c47d22454ca36a9ea87146d723e47ea67aa1a518a3294cd949d55af90f53bc,
  0x49d232f52aaad1ea50636c7698fb86cd456a6a6a98a674ad354c5a48d753eaa1f677d255518b1975c841f71ba4aaa90a2a42c58b4cfb868fb8094f4547dc0509,
  0x2ced830d11f544f25097e4447897f1949c7dc04d7232f55198746c37b06a318a27572f114621cf14e56d505498da843eceda9b063351bb1afdde5058e14a6aa8,
  0x6921a68cc2d1b2376914959e168da9f4d2328face3d4c5a4b050246477a330b54eba11109ea7199db1c8f965576764ca161f684b4c51df6a4aa645da4a5c546,
  0x1b732a4bb42057693c248c8d75da4f5d39d4c938772fd2775963858d751d0b0ee6ba6e922fcb91828740a8c8ca12a79de34c69da5530b653e374d1ea8da128cb,
  0x9dd748ca968d8bb768a11e5278491916ebb49eba1768f2fc
       ]) (by decide +kernel))
      )
     )
     (br 133
      (br 140
       (chk 7 3 2 2 5 13 (p512 [
  0x2ed2de4eddab593b99c84999de4a6da51cef4e43be676d266a1d8cea2ccef31c7da536d1db6350852a66ef66d7477877a958e3153a6ac24ab942888976b9f6c3,
  0x4353e59b4c3b9155a53e2bcbb33dca28f6d58d3b325de4354963ccca6a72a39474edca1665f9de63dde9
       ]) (by decide +kernel))
       (chk 9 3 2 2 5 17 (p512 [
  0xb3ed6614652bbcfb2671147c51c6d3e0cf305774b95f3313e27dde67a8caa9768fc8d7e2cd0d3ed1f2fc869ea9f69869a7c7707727dea80b94505ea7dace4ead,
  0x78808cd6b33c124a5f23c435d2e3ece73312e77d0c3bc8d7610ed1a6e36090a95234b91b4388767a12ef5184348cbda1ad728d5e33c439414254228d93571af1,
  0xe248d9a1a63bd9c86a369f7c891c364221af563863d9d454ec58c8799a474330efb09799a3749778d31da66a7c76b1e3e21afb1f2f52467c94777b3602bf1ae6,
  0xca523a1bd45cdae1ae47c9d1b5ac9394163ca5ea2b2d706bdde92a2cce1a0ed93a5231e1af509f3d5aefbaa8769e34959d214363ed30ee828679a76722a9f7a9,
  0x791a4f493ed9e1529746c5ed633b93eaf2528d8c386acdae4cd0d63894ccc48d2e3c6828dabb493b5de48c8da4f493e48dbbc61b3e021df410d799ac630ee67d,
  0xa945b391bb9b1430d417298b27a4c043554799a361f491992ef1f2d70d57799e9930e1a59c77c8d4321a779dad730e3e33429692f980a6cb593b30d334a49996,
  0xb38fd86f6246ef21b8741463a474318f1f276a396b30eaa48e877326649c976ba3e55d2767e5ece2828ddcdf22ecc746c52c8c8ddcc8d9232671b5d91b57e5c3,
  0x48d337dad761869572536118a91a2472a671b77d2450d768d8c5212ed43477bc42eddf673eec31f0c3b49434eec22763bccb61d1941424c31de63aae53541ad8,
  0x271277d9de30c7718767a2a761e3331f76b1f6c31f699ceec30d1f63ee662edae639de3e44552e15cbbb9bbec7431ae2ce4e99872b3c35ccf7dad6619dc1af5b,
  0xd70f1b0ccd
       ]) (by decide +kernel))
      )
      (br 143
       (chk 8 4 2 2 4 19 (p512 [
  0x357f91a5d1b999da5dcf942682d715b53489564f121af94b84da5d5f5d8a2aae8d99301a09da1f28a976a1a5e12b712156666769412a6afa87093b6c242632c7,
  0x5d47b3bec72a127caf6395093e6ce18d231234cd426083b5794748d5ae52462ece599a37352ceaac8482aa5f6bf12120a5f9673dbed0d48d2ed308697227ea64,
  0x39d0cb31334552e66a968784bbcbd96627d9e1eddeb790155491aecf11769999ebd9de97bb89730d232a4b30feefa39090735d93f330bb5548095a7399af6b7a,
  0x4ba476727a11e4f93a8da1c629e4f9809da788a4a4256a5cc984abc145b0ada90c351d29aa4c0464a6ab1a3b194b848ca15c96752e8b013c51ba09da1763cccc,
  0x4ccc35ec1ccc3
       ]) (by decide +kernel))
       (br 125
        (chk 9 4 2 2 5 20 (p512 [
  0xeedea596d4657294a946094a992c4769629aa469d17258b0c86aa5ae29697c394b29699b0f0d1ca535ae6199b19aa923335092b251646b593b67c346bc655b21,
  0xd8b5a1cfe1e58625c9392e79222848759fc97a5a3650450afeb3e8cb992e4e8710d93c8c21cfe7b7785da034b0873fd1d6767acc2470d7289f13e608e55ca242,
  0x2754b0c22d2e09f8ca22875be8e1eb0db3821ed319534b591160c34f920a588bb2c50e3dcd5ae574acc3486cd486c243061b6793b4cb3884ad6ad92c3b20a9f5,
  0x61a77ccceb5bd9f23246162a32e5ae23d9e29755578a5a8c3fabc6f146bf728eb354c51d6e518b1148d0d0cf35d1e394f31b21a6b9627295f279a90d2531b247,
  0x562b5e13432225fca0ae48d9bd4609743c35111471b49dae4cc278f727578eb1ec6f2a44ba4e54a04bbd4459d27578cc5d98c2b9333ddbc2ba8d7e4354f51442,
  0x48ca1a2bd0e27e8327182b593321d2719f6b94a6a13acf2ee75976ef0a399a9735888a313367c345a5aee52ee938e5398ad51afe3225288bbc4351149efebf13,
  0x42d2bbd1e6651a5e1a35c84a1a732ee808b4b17536b85dda68e33c4ba8eef5dce73309160d334fa1aa39a8ef2d2d725ca397e579ae2d6a34ba1c6ba667b72c6,
  0xd2515476791b52c48b06a3778eb5a44355b1cec233ed33309f2a6b686a8c8698b559ac4499a963be23091469d9aa5699a1aeee52e8e46c5de8f332bc51d169db,
  0x33c2da87a9922c186793f5328c7f5bd7f47182a59de9aa1a29b53678de4150ed72965a58b5de6625d4729087ada
        ]) (by decide +kernel))
        (chk 8 5 2 2 4 18 (p512 [
  0x92fcb4b16770927a4f4ca98ae50774f63611f15b38cd2fd05a4d042e6a64e95b5263733172b093a5064f350c32fdca5b9676b80862b9462ccd355ae3284bacd3,
  0xd474a599a229713386a3ac194a43542889e2c75bc8c294bf809498696929301115a5d744050d5b90d5691560ccc2cf013d62b4191be4a597e25c86a7d7625cc,
  0x1158493d9c6f22d35526021425f98231d162972758d212c68baac36ba768c752d1ba0963585455a5491521ea4da5c8b46cc78a9554d61a8ec066646d11404bf1,
  0xa9a32a7a84525534654f50adc5da9ea0b249a97f67abead8c960c35113b4a1965a0a767aa1a0a70113b5661b5d22b414c9db271
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_5 : ClosedState 218 (0x2000000000000000080000020011020000000000000000000000000, 0x84408800000e000000000000000000000000000) :=
  (br 154
   (br 103
    (chk 8 4 2 1 5 16 (p512 [
  0x461a468989e95b033c50d17381c4e8e2ed47b38b32fcb6a725928a4a912569dd4b8d9fc27d86918774f4a754ab2569ea1872148d11a1a0235ca1aaa91cce1aaf,
  0x7723a2c3482a1aa2a42206b113a818eab999921a59034854ba8bd48d9424b93a80a324661223719769471834393f69226a38975daab3319250acf458689d7aab,
  0x7913a76ae4bf2ee0a276129710581ace598ae1534727ca710e53b546e3544e8f2b94ba9491abe06f47c397728f87b48bb2eeb69534bd1cd7227559994713b111,
  0x4153e7c8bbb3a1caaa02354b13acbb12a2ecb16a9da77a3876c0d4e3723227cb323295215da535aa2a484a32d53b53a2ec81d54d73b67a4f08b3693a3bd21768,
  0x5d8ed
    ]) (by decide +kernel))
    (chk 9 5 3 3 5 18 (p512 [
  0x1579231ca57dec61cd35361b673bc29da69f1732120248d4d2861b091ca5d9de1b4ad4353f1b5f91b2956721a5d9d659cefadc8cb384f98d76a3b4c9ebcdff27,
  0x5de1d1b9e96b56c345d9625994b8dc247699a84c84f3778e5064942c6a8ac53b475334ad86a43592aa9e87b334ad27e1a79aa421a9d2e6465694aad8992b6130,
  0x398a954d3a405112a68a17e875cccc88a32c394ed31871b8fabc69a26919e60eab3c3521ac84fc355259cbb28c86a135b4c6021665d8ee2024e9e51bb0866ace,
  0x466428696754e4614a9f8d8f154d0d3d85ca3261c85014250d06651c8c90d2d1b5f890a9d231dd1b7f8398ad69a96973fc90a025499aa52cc4397eeb8898748c,
  0x83ca5c99b0f4520a8cc843fc6d7f1f2364c498c4d2123723ac899a970d395523c47ccce862748cd2d0934c44d1199a42a5d44a5dac899a691aed2ed726679909,
  0xe1d4eff26657d6b51f0e3ad454853372856966735dd3a40e3614161e3675d1dfe28a9c91169d85192062b33d3357654963332664653a90a8a7f90334d76ad53,
  0x90a7c7b13f0144d02979988730c22d0e7f8dafcaaaf64850d44da627c7c8e679a2686a1c8d9d6314f9434ae371f21a6eb4c62286a267fa388dd1d673b8518fe9,
  0x8a78acf21267472c2ae9a9b4a6256c98c04d5a58ad2e5d7112b6c3c6c869658c866bad23a29ca4650143491d16124645da22f12634530eb99083727d4d13e908,
  0x4ccb5909bbc65672
    ]) (by decide +kernel))
   )
   (br 144
    (br 102
     (chk 5 3 2 2 2 10 0x13143541464b1554a5534465fe22d092b6ce3fe4e2cc53acf234c61abb1167c9daf3 (by decide +kernel))
     (br 75
      (chk 8 3 2 2 4 16 (p512 [
  0x92329d264a91cab940872c1d093b6a2f30fa5d9da72907464138b6e55c9072d640b94c53b68a3176d575ea2b4ed0ad83bd4c5949233942eb4c73117033cd3aa5,
  0xb4e594bd455495568ad2530d40dea4460aa90ed6ba223b4819c8815adca35c7594d0327c91ab50a3b476902e51daad8f862b94ad43445c66129d0f5949727892,
  0xed21a37a633b3e6d65ad234a5093b6a2336a1c36062ab0d3c5324a4426cf0d67ab410f4b50cf256856a1b550868a15b551e5e21bc83b94aaab456c8d7210e67a,
  0xb6b94d4a765656ba59a61cb6714e8b5d8850a4952e6aa4145db14bf4cc344099f8690d5b56f2aa86d65237284fabc44a9c40a8d2ad70e586bb491a767c95b3ac,
  0x5cd54629675caec40836ae545
      ]) (by decide +kernel))
      (br 83
       (chk 8 3 2 2 4 16 (p512 [
  0xa3c68620e6bcccff28cbb062bf50d1650441424a6b14bf50e771920651a3e7f8d38c90d32443b4ca5a8e0e4656f6b96b40ca5a0751939035448b9195135d7731,
  0x25a63e881276661da378195b4ee4e524ad42686a521228dae7990935cf53ce6641e0655481acf0d3b54356c8c3ba1a294f956846c3486ab64644aec4f91a5f93,
  0x7869123d47a8e5823cc7b1eac31dab34eb948391f8195e1ca4fc1e66166acd6d4d938f9a1b14534e529a67d6d43869653950d83a3e49d1140d0daaab46b9114,
  0x2d6aa93e6bc14439556b8ac93f6d839551be06f520e459fe5f8cf41d9233daf0d10786c24839
       ]) (by decide +kernel))
       (chk 9 3 2 2 6 19 (p512 [
  0x5d5486a8ae53b83aefe72e1d95105649ca4fdee0e2f69f2a4a6885a282961ceba495abc965575ea29b0d42eab6713e415093fcef514ee4e55483982e5415f2bf,
  0x87551ea8688d34c3aad13e7795e79a9b45b395d1826bca4aeae43cdea76bfc76d154d0c54f8f557ab6a229aa4a32af3bc468fe9f9dc9cc38eb4cef63ac99b0e7,
  0x3bc14ed0ee48cc156c35776716b86ab2312a4bfc40b5cafae8839ecffa68ed2e41ca4fd353383c34535438690dbcb1469aca79bd4af8b13061a62a9a5750d1ed,
  0x3bc568c9aaccce5868378f29f21aac9ca76af6a1abcaadbdae3d4828f37a972871ea82b5c1ed5e819daad0a9c1e72e5099abe0e6093f0d6983b9af6d5546b8ca,
  0xd090bccf2527298a7a9e3330c651aee862ab0719417ccf45a770d54b5c6297244a063adda7a8f30eb5bd3a415723b652af1daa39983d90f073bc829daafccdca,
  0xa9ca434ed282e512d64569441cede9d08146d9b5bcc2a5579861f44446b3eab2d318282b241861997e9699dbcb78a2af518999a68b0cf458fa9928c51a1d7628,
  0x359e8b1a6818fa98905a68ff3955af915242a0627cf5296e516f7aa8af3b68634169a27427e9654abccf56d4413d6f9991917b27ab4a5698995cc7abcc4a98aa,
  0x414869ea81a7cf313e5293ae51530f64349a198d7330ff4b578d7d955b0f3999d77b2063eb153e2
       ]) (by decide +kernel))
      )
     )
    )
    (br 141
     (chk 8 4 2 1 5 14 (p512 [
  0x2a0a2ecd3285cb3d0b186bd6924343a9ca9f3be4e27a91a970d1eb29444a4a7a7a89f72dbc4053f2754b5c6189f0c327d6660c9cbf1051d5aea2b3e1a47df2af,
  0x3a466186334cc31bef6177537789eab298dbc9e93d67ab254d134f6628b2ea758688d17258a749541460a46828a32df4d27466e508b4c4cf868e582db4435096,
  0x43d4cb7d2494be46099e27c899860fa4677b795315c679dcff0d5f9297fd1c59491ad8ae3591ea59036ad5b4f8ef5ec698969f5f9237f891c3587270d798d164,
  0x4b53c91b36bf93c64a028294586b46bdb3c4a929a48b12e4ad868458f36d24566434ad4a5f2225012b4788b12ecca56c341fcca48acc8695a94be4ee21cc3187,
  0x207
     ]) (by decide +kernel))
     (br 153
      (chk 9 5 3 3 5 24 (p512 [
  0x1394af1ca324e586a267b2baf309d25c812be1acf54ca412e8ea9a762eb019ea9641c3d8b41e6c3474068a53c27e8b47325394f452e8e41d6194a7a9cb3e0711,
  0xaabb05b57c8186a9c86be59e54c324ad868a72e5ca7b17677b3c649df0b5f8c12950b35d090e511a733d9620767b42d7e2fca3a188b2049514d9f0d14af95795,
  0x869f2972fc60e06a767c4c8690742606a88a57c8f335c6b96d455c90d6084f25d071df0b4ed464650b09743b5d764347ca1b073954e212ad24486b0435d53769,
  0xd3a5c8e6274b91ccbf52d0ee5579451aa4e99240b942daaaa95233267a5fc14396130115aa2ce4adaef1953c7c86886a5d0e116c1394eb5f87b2fe3e08c5c947,
  0x386afc8cb3daa14948e1a82c66a60e36552505504534ad3059240cef52c9ca0c8d3a21b615268b090eb8390540c336128cbbd2e335764f5194e59e21d7e0549e,
  0xb82c0c4895a2a5ae4e4e5829def921a8280b67aa2c3486c164e35ca99ab3d416321ca49e1b495354520b4111937ac33d5fc04534d74067aa495b536462930d12,
  0x7693b5e7a2fd43325231a645bc68b0d1525144b9465dd264e49c9f2c44f9634950465541aab54eb1e6c39af3d087c39ae93a8e32ef10ebb89d2aa5dd264e29cb,
  0x93d1c2b68e911dd7e1cb47205aa49e860cc608995354329a91afcb9304662e4c140d54409279189f0df2360aec6a8b12ece691b3e924ec37b9569585491e28ca,
  0x1554f428c534f90eb914a3a8bdabebe2bdd635e869d2da9eb54518bbdbca952ca5c9d5e1aa5cc657e3549d53c14a3a4e2da
      ]) (by decide +kernel))
      (br 162
       (chk 8 4 2 2 4 18 (p512 [
  0xcaef0328e75bbe23230b92b45d98af181a1653cbf1477299b39808f18893d82c7c3ca9a56a82142ad274c94a5ca828c517664aa682c7e7a2bac55264650e1b09,
  0x58d54f60e2b49f3fdde66bac1dcef25e1a85859c3505518a926228eb330cb9ac89729ccf275530d4e4f91930581886bc486c9d035d85fa073d3e5d6332ae8972,
  0x674593d3b4ad256a25659b5bc619669112a86d5451ab44893e56aa462ce60e13c4e916972ff6729f477796133d3d0f25d9a6b4955a5c34a5bbde31109d2b6c2a,
  0x5099b312869db0434eb21072494759579472eca977acc5ccc386959599594f9052df0d5784fb4dfe27ca330d7f0b2de9393972ca415a64d844b9d53a2e6a7ddd,
  0x5854b51c2e4ad8189dd55462758707192a393b52d4351eb34d4043d9fe3fd3a27cef11e3c93c7f9de9d
       ]) (by decide +kernel))
       (br 156
        (chk 8 3 2 2 3 18 (p512 [
  0x3ca5015363e3c4f915b019195d29d3d14f23828d1a555d4f50588a4f03056a9e98c454d819d65b54d574ed42d29729114667a2e4d51465992e80a74c13364eef,
  0x93bcede49e029d356322e50735e46948b7b4d23202a9cc62621ca74653d4c57b4a63ee5060bacd33c4ff89a0e29c59bae3e1055794f6f9194da5be46a833eaa8,
  0x1191078ca0327414aaa021274a9aeed276ad1016ba3c5b55576a7a35eba8115324e28a14
        ]) (by decide +kernel))
        (br 147
         (chk 9 4 2 2 5 18 (p512 [
  0x727a56a7cc1598bb2034b4ec75c8c0bc6b2b53a60a8cad93d809d6b38c98b1ff49464b2a322b7777299b5d1763fab6254a566a773d2864f5414a5ca66d3612ef,
  0x3252529619e6a957acc436d69187f27f2eb794f031625da62534a6a465fd2448cf427cc5ca29b031cd23262a34e8c52e4b128c3d8ff1fd5ba4d9d3b6087f1ca8,
  0x9f4b848a1cf31ca7f27d4e39452d24af90d9dad63b1ca5109126481284aa976424773d86d644c95a524a54e8e547c044fae423d925281349e56c36b3290ee539,
  0xb16bf1aa69c1d4e21c5721a9f09eb3884ca5194a84f6c3094650ef31197993eadd0c44a3221215af767a690d46582c31772357b94205493f8f315c48d0e7f102,
  0xe0e524a48bb4061a50cc384a7d7e2a444eba75284f312f07bd89f29282aaa769ea80d045f9863f90f2921aa1986919e73db38c356d315ec9f13e3ba328981ba4,
  0x32b7439db041ec8750cc312a36876a19524fb397b2ec731822fa8ca6ace5dd0cee3043db4d4315548b0d3eaf2963aa761a69f53d8fae8a58e69734cbba48f327,
  0xfc2441d6229ab125cb9aa99220f6b568b4d8662d313e34e629187948d097f9aebb0a34faf650c7b44cee13e28cb92ec9f4097f4919b6baab3d17f43b38ada12d,
  0xa1d55232d291a0f3d1ea58cc46b90127cb9172a913ea1a9aad4293125d07a586ba3ca30fe9f58a7435d86918d73569a0bf40d9d2e25c7f4
         ]) (by decide +kernel))
         (chk 8 3 2 2 5 16 (p512 [
  0xa511868bb989dc36ab4f502d6a9ea4356284cf430e1a88a6323ae8ed15b2947c1167f43d1c5255f5554bbba8e51d3d14fbbcc62227aa3aaa8727b1191d75df03,
  0x46f913a409ff49a8c24292f594a1298a0a14e29d3172cf494a0a9ed5464a634d8f872a033d1f331919072ce84a0f3d889013b43e66294d350526311436964444,
  0xeb1ca1cb6f6b90d7fb4d119e94d0b5903658699aa0a9a435de504d73cebb1905ac814b966e586ca511a585f96b3263f3d3550b15b2948c4f6a6569534a62685a,
  0x7b28e5dafd4386c65293e51f2524668246692598ff35c8cd04869aa7fd243fd1394a82466936f226a6e1da63942fdcb414a48cd35d6314cd2b4a5097bbace
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_6 : ClosedState 218 (0x2000000000000000080000000011020000000000000000000000000, 0x84408802000e000000000000000000000000000) :=
  (br 140
   (br 144
    (chk 9 4 2 2 5 19 (p512 [
  0x57881ab6346d469f2bc1d7794266a86ab57e3ac399c62baa79649faa8a762bfc578ef5d92a30d392153f0b12a5298b074694d13e4ea12ef2eced13a78bad2ecd,
  0xc48d266bb28299b25461a69f3253a1d70749c2761ab708b4f95ebf619272ed073cc46a0e79b5418a6abf50d4ee31da758d53ad3e4d4ed4346a98a4a9da9a9bc6,
  0xa3b4c315d6973bd4ab7062ae4b13695d4cc37b14c94688d3ccc9079abcb1a6d043cd5e1d7054d4f55ad635d4a84692b4d10d37a4669ccc3fcc74592399d75362,
  0xbfcef1da01dca50d3e84bac33d1672a0e77b253a27c2b461a760e91bad1f3b4918e54360e8abbcf51aa41cef4e98b094b88935c9f41ceb20e6f20e5e555759aa,
  0x617f533cd5e5e64e5bd1551bfd4353cec7f962429921a6ff4255a628ad15b338385ca24b11630d3b42148778962ad4d90d176ff324c55390d27c1cd23b78ad6a,
  0x75bd432fdda22d09086bb4ac988a3b7b5cbf7f99e26659b1cd7779d63bcd725c648c77fd053329b09798cf3ad155343bcf3b2c2486cce4e534399e617f533cd7,
  0xb57ea181895a728ad59c1dd61d6ff1fe61a12d520ee526a6a8e583a124d1ca4e9fe1951a3fd728110729d1a78c549588ab560e9a94384a6c31d3146bd5e68b0d,
  0x988c95be46a318ea39aed37f90d394c715ab7ccc4b9ae72b4e0e29c8da7c31a472b254aaa4648d1b868b184bbc18c1c829da77b248da46ab98725dde6983183a,
  0x59bb4919e6394f127e0e59a9c78a0e799d6c31ae839273d49b798f3598e52cced7584e9833377a5c8d9aa849632af230c65d9318d9af6f2624261a4e88d56b54,
  0x2ab0d57478a378910db69355690d3beba6f0d33ad3e5d88dd1d362c47fab4f55196f50d4a4349d
    ]) (by decide +kernel))
    (br 132
     (chk 9 3 2 1 5 22 (p512 [
  0x59de95394b6ab475a842b5fe77adc4a9decd44c31d430b5f88696331e8675bfcd713a639ff0b13a2858ea48af7289f3258a20566f30ad6b97e33d6663c4edf5d,
  0xd246959de3bde689a162dd233bc77a5662bfc4788fa48efa6d8467ab63bcb7b09fe9d758eb0eb728f33ae92a6d8464bfd0da18d342cf328485bbc50d0d8e1927,
  0x3575883d4d1b15346dca9abae02395e617f1b17e25ea68dcedde2ec5fbbc9394e2fe870d7f8526a686c1c62bfd1312e5da2a52bbd6e3fc9a9debf2a676a5d9b3,
  0x16995aae330a34cd7eef44e6acd2ca2a74b75a0a808e57784bb55e612eeb3cc4f9dec73366a3ac85435654169b1d15a266b7c360e4745f907a98712b53ae5227,
  0x8254857f9df0d0976a92ab3a69ca3bc7f8ff50ede57b5c79a26971e64b9ae4cd7333f0221a75b7d5c7fa26a79aab4203492552b7f8a6c5495525de5fe1a2b541,
  0xd0bf76bbe774d0a5cacc7b290d324efa68256c2e529b053150da48589e6899dea10f36b9dec99a820e289d765535da80d2489cd50d1d6ef1aa4dbcd2e9d1fe77,
  0xaa563840a556617eed778325fe77a561a5242947354d492ed8e0f25dd8e1aff35c3fe1aa4c1c59bac7992a529d6ef458529aaff3ac76bbd6e58d490ff4a9ab0,
  0x9aa4e8fa48ff1caaf30d2b236b34aa84489e6c48911d6b5cd54942ac442aea7796121692a516248cd77f85f9665d8eaa12c5de2fca18a12c64660bfe6b0d1e62,
  0x91454428ef4acd446dca2a6ef3cc4fbfe6a5b44fbfc
     ]) (by decide +kernel))
     (br 89
      (chk 7 3 2 2 3 14 (p512 [
  0xe4c7525ae83dbd4376857c6d870b10bb78ed3262a30e4e49e3a53d5d3bd02f320e2e51f3ce728d8b722c95c14af3cd07a0893c16ba49d2b1acaf3cc9cc1d86eb,
  0x2a71b13b0116f4550149d4172c1cf520e7aa2241d416a93b24f494d602ef10772a2a21b1b18e4355d4
      ]) (by decide +kernel))
      (br 174
       (chk 8 4 2 1 4 15 (p512 [
  0xeb3e409ea9cb1d27192ef7fbcc7285dbbcc77689f4cd493c415e66cccde76b1c8a9ea6399ee5b787fd8c63cce8619258bb4778cd63aee67ccd7e17f3355d870b,
  0x46c52bd4e668a7286a6929536ea2355eed19222f06953162b0d14263a563952b5f839697234ac246ff8aafc8abad1611b1549e825a52399bbc35ca71d72b22a4,
  0x3f2b24e49c99a4e4d54b6795f5324f6116e57a75d67ab944694b48cbb8a8aaa0b27668bb5bd435b9314ae722dcf10bb8abfc7fb5c7fd0e26c714657a9a5ba622,
  0x1162c5da1c67b151e33929c7f9d63ad
       ]) (by decide +kernel))
       (br 97
        (chk 7 3 2 2 2 15 (p512 [
  0x728e6ac35c6729136bc6cafafe4154391a3e2bc71add15959e279a0eeb09f4392e13ae5809e227d1f71a264cdae25cf5798f186cd4154f183856d6eeb729e727,
  0x38c22c9f7699e7190ba19ab33266274d7859e6e521679cad4b0b
        ]) (by decide +kernel))
        (br 160
         (chk 8 3 1 1 3 15 (p512 [
  0xf46dc62aeff47c97758eb4cc69a6de6354b1b0ebf1aa56c04f577875284d7415ca19a3b636ff19aef14ee311b4e99a9b63cd435ce3b18ed1ff1b2dcd79c94f2b,
  0x2dcb6b2668d8ad22c66b588fcf493d35deeb29a8dab69989b2b7333cc5fa1699a5493a67497789f2b70b2b6f3728b1e0cd344cf33fdd77b28634ced22d638d91,
  0x10748d810aabb71b2719b82c6c585995543ac9d5f83a3679b945d67a6643b4e5aaafc7ab56663b64eef182333074
         ]) (by decide +kernel))
         (br 154
          (chk 8 3 2 2 4 18 (p512 [
  0x717663bc477976639930144de74f0bb3ace38f93333cbf4ae276b18e162c727c28d8e8992a9e93f157fa66679a63fd154054b22b33798d358c79cccf15adc6a7,
  0x5c4c8da3e284c72c491afc56a3e9ea2b013b5de31c639df2347dc635cc78988aa2cada2aa11e4c979ccc98a7250c5db1e2a28c4f666a59fe95c051177a2634cc,
  0x8d2b2c4eb0bb9ea9f3bcc77fa1b1b0b9244952bdfe75831e86698b924546ff3bd3e3bd9e6489558c545c9771e269b1c63cadfe779eb391de3ad434fbcc5c97e9,
  0x9f4
          ]) (by decide +kernel))
          (br 149
           (chk 6 2 1 1 4 11 (p512 [
  0x11d22677c55573951b2361e2ff3ce9645477759152eceba1886a17155fbb4534ed7f9054050d8aa9c699e61aa79a025dc4d1f29aff53949395da55dd739
           ]) (by decide +kernel))
           (br 83
            (chk 7 5 3 3 4 12 (p512 [
  0xe54d274e54929aa5a2a86d0c2562a9394f50a732363bfc838a32ec999eccf809ea22aff63c4c6393e8085f977275adfe89b8ca79e299834c82af92f07525caf3,
  0xa31534561a63afc63c8c17d0e51d6e5bcd348d5a4f89f4e58ef127a5693b0115b50e965d8a34a93e334a3284a18c6812467727e4
            ]) (by decide +kernel))
            (br 114
             (chk 8 5 3 2 5 16 (p512 [
  0xb4927a43483d552910daaaf694a7b2742dda17eef41c939d683d4d7b2a73d998b6d8476d4c8b9c8d72ea7547c44cd376a7a3b4eb6f216bb1ae859da8fce6936b,
  0xbbba94bb4b3e6652d053b476c9c99a4f3da78aa83ac2d3b49d1f3cede41dd6ed0ceb136f3adda7aa9f6d1de83a3e53cd55dd1f198ed67cf67220e79a72ed3ae3,
  0x7aca51d0eb76a3b391df3d998f527a779db0724f13a7d4c6bd99839e661d230eb829eaaaa5244d294f4899d6de5564e4150d42d763329652eda52eaa41d4b23e,
  0xdd442ddaab9eaa7a236d0edb2ab475c76722bf0713386bbc62e9f0120aeb29e99bce7b7b1de838a5e064e18e5c9df1598a3694a7a11a64c1e723ac9d1d65b57c,
  0x5553b4f48ac1c8a8a39d9a6bf5bd43276a1c2c4a491a2ad5779a66ba0e1aaef9eccc3b55753ec214783a9f1549e624ec75
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 19 (p512 [
  0xfa870d0bf86a0a808d73b4f3246bb21a82da4f120d2442e1a57eaa3beca3d4ed1db6f354a4bcedb2916e3bc77c36ab1d12a718cd20a7a906922930177ce666c7,
  0x279da4683a161554c7324abfea76f24e5892a66afc3cd2a588b71e76f1a6bf93d2449cd73cca497e415e5fe85d0c9c9de94c6dda22ccd3b448d6f3553b3d6f2a,
  0x8e8c0bbce37ab5458cd7525558384edde698b13c5c6954157e55d156acf485d0e670d1e620539254d741ea63bcf544c7abc51da490d3c515122859e677d35391,
  0xc1c3d692e312742ec213b60ac676c9cb09da654eda5a8f0734ca38ef0b13f1faa85ddd5691de8fa17551db4720e85bc69222a91bbcf171afc22d634a55a5253e,
  0xd23192a3a549f29aef17f078a85f9473b5bde21934d4f6364c42869a98a771552616604a35a56308b27d5e51aa71542e861a6d7056a2cea8889752d469195578,
  0xd4f5071761e57eeda9a0448e3676955404f5998ed85d249e96256a9aa985192eed0e63fd0b50ded7e75a54578779ff553a955508852c78d9d8b4d4c9f698a6ce,
  0x9897b5fbb53305fbb69a3b45f98333266f3d691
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
   (br 95
    (br 133
     (chk 8 3 2 1 4 14 (p512 [
  0xda4c9c60976699155251b4453e25cee1ea9121a9f2c694a9307639492aaa4c34ed50e42136c725d0946c5552e4320e33d2e63a8c90a2a1e52f23779233d60333,
  0xaa4286898b34954558f1b2564ad13a49458094950ddf092623d4a2dac2ed8e408eeed0eec3868a92ec719dcc79090d41c86b4c76b0d3e1870d4250121a84a42e,
  0x4ba5643d8cc75d886d1d2b58d5f150c7919c66196b1deed30ca0986b90af4ca8276ab42ed32619db31b18af30ef625c83cad8731c56a1a2b50dc3af69f69c848,
  0x299470d47c8fa0e95bb5414a4c32f69584fbd4b9434958cda6434778cf
     ]) (by decide +kernel))
     (br 137
      (chk 7 4 2 2 3 15 (p512 [
  0xe6394922af94ac7ca57414d5fe19a8abe5d71b1151cb2946c3963749404ad7598f09182759864b87b8396e0e554bacee63ccc4cdca2a260d4dc654e0e3d58f27,
  0x116ed2f631ca3abadef9053a2d7616e8b48d745d98f531a631d7680cd410ebb31f0e31ede4acc1199468eb8ca08a1394957c8cd80bac699ca63c1c1868b4396
      ]) (by decide +kernel))
      (br 141
       (chk 8 3 2 2 4 14 (p512 [
  0x991d043ad3ea398e699c6202c73d56f3ad5710d31dc677a1e463bd9e2a658c43abbbc4fb8d295bccc414e54f9528f84fa1a8b4ac47a2280a1a55e627749dc6c3,
  0x192728e1b0905dc15c669851cc771c1477c253e1df091c7055b8d37f94d2b45bcac669ab4928e649fea310e51d8e025ec34d3eb722c7fb1e7622af922b354850,
  0x18e4b10e639169f4ecb7077778c751dfe67a8c828c77f847c145b98eff4cb4c1771d4f53180a22829a63e4ef3d4b77fc8c518a3a5a0a3ada69
       ]) (by decide +kernel))
       (br 132
        (chk 8 5 2 2 4 14 (p512 [
  0xb2b19e9596e2b54631cff13eadc9e865152928a94d2d5f99bbc3fd455093220e75ccca3568a29fea1264ad4ac779ff27a087fc359215a668cd63bfccf3ae4701,
  0xd16321b3334ceb83890a1b3b23eeb21b437f886bfe4e22cf93545d89aff3ae46ad15e30f4b7f9a622b072c6ff3367a48ceb296c0c1e921d6d31ff431aa7fc8d5,
  0x56529514a2a3af923e59d4552d1f919279d857a4f4ba1bfc8e876c3463a8ae5839766351f7fd24509f2434f95060e20a957f99b3
        ]) (by decide +kernel))
        (br 153
         (chk 8 4 2 2 5 18 (p512 [
  0xc205ca18e8b1e4e577856b9466a3aef938ccc545caaa1993d91a22e524666b1c9ed260e31ca31332786c047287688729dca3b27c3b4e53db1c78c860e415c71f,
  0x34c788886a92990c4644795048288b943c61ac90d5789d65bdeaad163868b1c355acd90c1c536aa2a65bd56929eac2145aac345186ad555a64c849ec460e75c8,
  0x4b608c14a54b1e6d2ef050d554777941728b7152e53267a27b2713e4896e93993612ab490c91226492a7695b755a415aed4598e779bca3aaca61a078a1e8a94c,
  0x3c6c627dca5e51558529515
         ]) (by decide +kernel))
         (chk 9 4 3 2 4 18 (p512 [
  0xeac6bd83961a63d25552f7633bce633d46ed5ac1da7f1ccc651bac21d4e75b4c7a8a731c3da5c3958eaf1fea376c8c485494c64675a774183882a0272bad8727,
  0xde5ba3a455d6e31d7014c91d4469e060bbca931d217fa0b15a088893b4154b48d5f0d24286cc457cf42be1b0112360a97492b631d6328e464fa97355396331c2,
  0x472b49f7a931292989625092352e8652e770d23b11779d62866314c5dcec98a2a91a8c8a9494855e51bd41e4c1098bb6c7232873b8698788bbc8abac86a2a48d,
  0x334b5895d4cd37f9870d2daa7986b929e5062a609e2759f2e32da5ae0e619c67ccc434d41839c6759ca769351fea73054f3b6227cab63f2108131d764eedea39,
  0xa88bbc829310a714c35762df0d4c59256bfe461f28ec8ca58af31dab2b27c31cd39588ebac56b4d336b075ab52b698d35194d91d044c4b9759eac383869bfceb,
  0x95d745b5827dd6e529695c7d23a08434eb95abd870709dc554918e699830d1551334d86aec86ab44ed4b86b24b1a222661b2b28e648a334e1aaacc5fe0bcd2e1,
  0xadd6504ab8f9639553253ba0a3a5bc54c371846b0cf972c7c4354b95a2221b3b4ae2a918ad18e2bcc772c5429753a2bac61c8ab1ea72b48dda4c4445a69da523,
  0xeceaf538d35bbfc53e02a0a8629b5577a56699c6c78ac8ca28a731cd33b54121a7c8cc60a1a31df29b18e69a87352deb192a76935a0abe2a45476a027ccd4a0c,
  0x2ddde50c7c963553bd01639431765ca62e34066a2646698e77c546abc622163a1a774b2ba276ed94a035586bfc9e9fe888cf28c394cd809f2eb095335f27782e,
  0x22b0114b80854b4ca37a93b66887
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 105
     (br 152
      (chk 9 4 2 2 4 23 (p512 [
  0xb4851347c63c45da20715a084ab5d5a17656b54eda29232a4ad18ea31327691540e8241e46b37a8a4a568fa42ed38c6096631d672ce4e8dbd53e514f15a61b0b,
  0xb7538d54cbd4aabcceb83c748e86ba1a6abfcebae8b753879554c776c44354e54856d4a60e14ee540e2644cf58d88da8483bd63a46e1af91f28a844ebb154c92,
  0xae325694554b0d756f1a31cd79193d526d2ed7f8593243d4f12b56e95dae0f0d13e3d4a1638f539489962a95b9033c59b3551f719ae75863a52a77994f2465b8,
  0x81c6c5be061db554eeda4ad033fd559e8b5bfced3c53bae812aff2de06ed22ad53965313081b8d3e899ca2de5dad215b6948d4b539772b48744d17035b8ed22d,
  0x62a7aca49aa0e2dcff56ca695b0735caeaf2e390c9c394a7a8aa09275167a506def5839da8fc8c7695735ca6acb4f908ed3d58e49c3b4f54fb1ca59e2719eab7,
  0x518e8ab8e422569eaaa5fd2b7a8f571c54768f127deb215bc0cac915528f214b7a9cb211cb15a78f5a09416544cdb436a56648a772c86d707095285da2075d3b,
  0x594719af5d5b5552da35d6faeaa6c72968faa671cd4574b30a75049731ddb1f1eae31e6729eb3d8a8b3bb42cca96395af
      ]) (by decide +kernel))
      (br 158
       (chk 9 4 2 2 5 21 (p512 [
  0x950d3d8e543d7d4183886a2b033e48749cd741dff091e25ec5c88b2852aaec0cf98a841d15a7e3d333b63a474e584881a3b1f9a883c0d392bb15252a2c2656f3,
  0xd55d8f56bc550d7c91f44cf5172899ea6bd748ad3d2721aed222ad9abfc15ae533f1f4ad135b9f22b51f27d2b758b32dc72be5ae3e5291ca7cd141e52b729d63,
  0xcce1a95c1d1b44c4ae0f157893316e60c0dda29e4d9e2a74f881adc83d1dc675c7c76876c7e9a888b3d045baa4958a94d568f591893a52ed4561a6b84396e588,
  0x474b34ae0eeb1e221aed38d3353c78b5c44bad6f1b0b72ce26758584fa4cd9cb1ace0e2e6b729a9192983d86063b56716f0327cb33ad6235e6b2729e2b4b705b,
  0x6d715a72992a09ae7b1667293386a0688a1e0e1f3330e5999e256d142c50743a830322b135b83e4e52dea7331e27a9ca9cd155f231f250533899da7897b54d13,
  0x18ac0c434332b6068a8f9a99114550e2230319272c548ea2a8990345486b250ea7b589cc75291cb15a7881c56822227ac34f999c1c7aa7c4151d2668e95aa726,
  0x12b21a94a6622ac7c352b789dad70f92ee525694d5161a1f2a73b54d8ea221caa71ca991c74
       ]) (by decide +kernel))
       (br 142
        (chk 7 3 2 2 4 14 (p512 [
  0x3add397a99944d4954d2939454942f9a78f515a7aa647c8d50ff5338d4e284ad4c9d6b7b58b7324d52b613071ea1498fa9e065158f1f294d3e0e41d7228612f3,
  0x4e22ca7828d52ebd47c9aae35bc0cd73ac4153e434ad5baaa5c98e78915719ae75c7c63aae40d0d22a71a46f5236ed3e56e4547a9f2b7144a93d8ad75c4c1aaa,
  0x23e0b4f152589421daf53da461f5292aaed2
        ]) (by decide +kernel))
        (br 154
         (chk 6 3 2 2 2 10 (p512 [
  0x40c31cd77fc851b1ea455af2b1f272a46414f96b8ed4549d4e4ad46dff1315256a22508ff5cc7c31dda7a96f47c40ee656c25fe7191f998d748c7b3fe270d
         ]) (by decide +kernel))
         (br 132
          (chk 7 4 2 2 4 14 (p512 [
  0x77c8579946bb1a9b0a15895e957f9496ac34394b3aa74d8f8d589820ed535e9a76d0441d42b4d16922ea5a5cb032d264969a2bfc72a0e7f9235668a94a861aad,
  0x3b483b94f31ca76cac3e8ff76a845363e83c85451451949b31d2118f4d5245ba0ea683ad151553542e581894a570
          ]) (by decide +kernel))
          (br 143
           (chk 8 3 2 2 4 16 (p512 [
  0x7ca486c4c83c455aa7041cdf4548513869da75878c85e733206999e240d8d53572292aa9e30514779b9456bb6425862a40cb9508e50ff56942ed1ca83a9e5341,
  0x4cff56adcac88aa9a959feb7868952ce52a10b92660a729da564a6ae62a394ed0b9aac567294d3c81a52829452dd490b748e06ed868ed20f154354240c83c34a,
  0x4a5211923fd5eb39366096758c348911b4e5216b9114850d57ab4a5a721aec915e4dac61a29ad756cec819fe958b14
           ]) (by decide +kernel))
           (br 137
            (chk 8 4 2 1 4 16 (p512 [
  0xa52e75394bb35c5492b5ca360a94872c54f5b68a73947f98259ad291b1a3fdae649cb054453b390a0adc7f96eed39652166ed4ccc148cff4ee1a21a71add4ead,
  0xdca4b69da7592a16ef5af972b487cb5dcb511074acd78283b62b55508c1454913252b1ab297a8638819af472ecb3829ea95d7573411731102ccf9638a92656e2,
  0xb32aa64da453c9c5bccce524ed71831b1aa72ada7a88b5b4e54e87fd5459bd54f255da57d274ccf9869695546bccd1b2d2b79
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 19 (p512 [
  0x115e58d155bdae0e1369f252b7166485af0b16f1b2470786cac3b56691967858ad31e9699a76719fe2b456bac16ef186a9c99838ed27d3b16e2eab4892e65711,
  0xa6168d836a17154850512945616d748d1b17246d0b7ab8d8e4542c71546e06f535d2320aeb5b856a0a8abd4a1072ab46a9ca6bbcd0b0ad7a9f2b7909493d60b4,
  0xe0549ed6d18e21aad2515585290c73d9655550ef10f5a4be4939f2b715a72a4e8ad141ecb92ed2e1cac7518c73b55e22b614f89f56c2c71c6e670d1ea2e5234,
  0xcc194bfc29681ca47d0fb217fa6c9392a0ecb385a061212c69ab4c0d6e35eb2ad7686f0f538e2a59add4e49d154846495af13e452edead9c6a9894d254543dae,
  0x572c855b0710e4a44f9372122a94ad291d9c91dfca2b8c6b982ad7f8b11668a89d7aa9ab709f58982242a4accbb6b8a4d84acbd55f0b1ea1eab0d24fab78a6db,
  0x529d7a9331ea5d5cc848a854992f5282b9468a74eca6da31aa68fa09da088b53adcaaa94788aa96e458a73ab6a64146972bd5248cd54aa35ea5543291b531ab4,
  0x91ca5956b515053245ca92e590853bd65239464aa672bd452541948f58ac2c7ac8c729c7210f3728a0a67214a6927aae69a2e43951b3954c2a60aafa8a2a4ac9,
  0x429189cd3636f92427c915275212b553451fe7c9ca2da56bfe424564e1db1591d04578a97caa6909ff291fe6b9338da8227d1b16e8da0b239084ce830b46e534,
  0x9cc2c4567290c0c81bcc52d55264f142e724549cb5cad5552390921a8bfca6a9640e
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 160
      (br 145
       (chk 9 3 2 2 4 16 (p512 [
  0xea366ba84c99e93d06681a8a61ae4c9235eae5056b969a2a2a1a9264e35759a8796b4c35160e40459e9264903b0d35458f8abb1cd58990118eaeac2a2a865709,
  0x93030f1819669d5b8a2c853d0ff7cc548ac2d5ef513a2755a5c91f8aa064552b6360225707a49014566a2374d4d4f9574ed9890122a83b549d07d4b95e405724,
  0x7891b030f22b51a60a8cb37790142cd53c4989e29ca43074b83692b0348481bfd3a48491404f91153c4c949e0640cf951bfd4e3c48092183a8cf96b890a028a9,
  0xbbc59df28086f30e6aeb8aaa208d77a3e122ef459831541ced818459de16e8b6a880b54c55c9e31541e662cd034553538d318dcf43c9213e5466498220e4f131,
  0x226d9c46cc780c0d21669551273aeab13aec544c55d7ca2b452068991f44d798aa4249d0317f2e63ead456033504aa6b1f5ca2690bb4838b3d8c59adeb1cd480,
  0x404b1a4e40606908971f
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 19 (p512 [
  0x7151574c7819d68dcade209550eaa295397ac0d3d165769ea94acc36c54a96489e9730338c769f2a118e971339ec041eca17f9c6a917699d0ceb11b6bb266b13,
  0x7fd56babb406721bd7357c355693ae075d18e46ee637ce656212c72931b49dae172eb2aa255559eca4f5266116c54c576334c55b92956be4988f54cd16a899ac,
  0xd685933838b992f0331d6e1c6eb31d0718e4b93a336374949e0214e6386aadc9ea95c685be4ed0eeeb18e2dbfc0f99ede50b378b6a918eb35d87a9d67cd74cd0,
  0x3bd75394c541d15908aeb145659177cf46289d4a4959ec7d15406124ac595da8aa54a95241df3d84a2a85b95218d89ec251f23e8ac04f59ab24718b4c0d1b7f9,
  0x48284c94e792be7a263157693b1f27a47ce382a62818af7cc6c66c84f59abc440cb6ca53956dea808f5263072847aadd013962a2aaa29e30326272c550b4063e,
  0x14b9a29da41deb21959031f240d33336ab050cd3b6aab0d14a2cc51512a256ea4a53a40ea257cf63e22b1f2073d21681a2a7ccc4415af2b8d9311fe829ab3d3b,
  0x5ad5838aaa8b077a8f5a184f9aaef3d47ad74ed15d25475a668b77cf62a20b213e4aea06f51625da4294bbe163bd071730b276625354514d28eb5d557982885b,
  0xf98fb8c8189f2b75d3b642f5037a7dfe80a4e729ae838cd9ff01202e38da1208a9f2a7c3abe4b8ed3e56d3fd6f031cb070b75da8e95b8e3f3d149274d718a535,
  0x20f6385cac9591a99b2a3e49d2da95a9ee5654508ea7ca5692394ff28e72c557303063be6364e5158380df1b5b98e85e1e5615263cad034d6be2066f2a290a9a,
  0x42d274d4ff12759ada9989f3fe42535f307306618909f33352e0e7fc7c8fa42619d6296e53e521839077fd243fe3e93d0ca39fe6ba428f8a3accc347e0e
       ]) (by decide +kernel))
      )
      (br 145
       (br 132
        (chk 8 3 2 1 5 15 (p512 [
  0x16927d315433cd01236eb8e9350b741cc5a4a6a89c356121b1b29a4066aff56a84649fe52e86ac92e1ca6ac0cb0a868296f50bfca492eeb8f8869e4b7a860f45,
  0x56b209ba6a3aa1c36ba4048146c81c366a4d5014355ab0b2426c535fe7287d83d261a1494ad8ef346c63c0d0d09b8696995bfe6a5346bc4c7fcaea2293033e44,
  0x1351fe5263e899d6c513a4a95a15abb30dca5b8ad7c9018588aa92abb5e2623e89a7457b55d629281c056179890c3480c760e972021ca8ea2b0da6886c
        ]) (by decide +kernel))
        (br 97
         (chk 8 3 2 2 4 17 (p512 [
  0xccc3cc9c26bd60e8d9ae46dc689adc4cd210914761a4d1ea59a43551e478cae0e20ed1a56772ce1616ee38dabc21c46dcb016792b1ca6299a54ce395c056eeb,
  0xc5010a99994ef544d2e3d4789eaa71e25ca5c514912789d3054f0d0f553c85470738c514c52688b2744baea64ac7557a90d06e97415ca3c93d8f94729c868f29,
  0xd45497250c0425e1a9c92298a561cb4d80c2d130ed28cf193a9699a36d7086a9c975be068589735dcb1f10e256f13d54e09e871dc48ccd166b96f2a2458a73cb,
  0x13d12ee5155329d44694f2b1ca28d2e3b96653b
         ]) (by decide +kernel))
         (br 153
          (br 91
           (chk 7 3 1 1 4 15 (p512 [
  0xfa1d272b507326068d9ae2b5d6e51919eac2a4a0e8690d244752b41e563a9a1bab14a3c9652e40cc726c9704a991f5424750d21b4523a80cf5924550d476baef,
  0x763eb0abaa495a404ad83be51b35c434ee244c7838c78fb8c7ca92eb0777184bc060e6ba3e2ab0746d0135e1a4754523a9ca0e56bc4eb81cf4a49f21ed426488,
  0x3151f51486a0a5250da2c1c4
           ]) (by decide +kernel))
           (chk 9 6 4 3 5 20 (p512 [
  0x89053d64221cc98698e9b83843c0caf31c818f93c9034383e5e621c0caf4a8f35498e9b57e3e59c8b23af147d9e404c76b8c70f62bcc74d83713f2f072edc6a7,
  0xbc6661a88d160e44425d0781a6a72a36525de75e0c7aa1b159e90330e564eb43a5caf41c77a0e9b8fb3c23af34358e0b127a1c8189f770873cde27ac9c6f20a8,
  0xc9066638a62750d31d0e972ec869765788763a6e16d710bacac24d45da236129b5b1de85d561a2e4f50a9356ab0d0d57ac14a2aee9224413f0648a8c90a7276a,
  0xa554c04436cea7aee920ae27a6d632bcbb0975c942589c6578e35da1e3ec71828098e31d0d4050e31c6395f0179a224f5210b92bece639bc2989e8712ea3838,
  0xa76ce486aaaa7d144690d1da8d379e622d42af83851972ef07b77c042a4c52e5013dc1d36414335428e8f301101579525dc35c61cb214d50d14560e0f552b2e3,
  0x921a21aa95e6aaa6c860eaf056a9486ae45caa45c95ac58a92b4c1b3bbd2e0deaf90d4d8e3a993d5e54d771f0a9779e61331d4d54282848a02ef868f3444809c,
  0xd5c982970f652843839e6719dc439d7474d860a5c8d93a13d275087d2b5e23052e8751bbcbb1e64e47cc05111f2a6c349ea8a79b54295324587cc3501379e6a,
  0x52ab4c18f6b920279122c1b04aa98a568c3ae545528475e6b92b53a4348aa42f33c90d24359455824850d1d681d9c529551e4a1275
           ]) (by decide +kernel))
          )
          (br 83
           (chk 9 4 2 2 5 19 (p512 [
  0x126250ce479977277f8ff3cc899e662a2c79b062a22af3284ff1e45092f2712e799ff4f8094f2f2f15bced40c3b60e8aa070d1637fb5c8ac045db8c8ac4cdec7,
  0xa20b6786c0c18d5e4d5034353aa890d456baa993bfc958f18f9f211b1d839ae718475216a9db071db03799212067891ac50adcacd790c34818f978cc498a06a,
  0x58aa464a2a9c9222636f1fe1b030555492140a06bb5193510da5ac63c6bb153b49caba7899276aa28a907a5977215793141c4895a0eca3515023248d2bcef0d2,
  0x44d3af303caed6e83b8c314fe78992828b12dc5895a5b9fe3e59d2b0ff490f33186879304a10cdc0d21304fe810aea49491fe0678a2c2346e104fea95d8b7c84,
  0xad2d5f79908b720690a9ef11e2408a186bb64f0744c8a8f193b5c62a3a9aa2a58c9cc7c4d64e8fd3d5d6a87891d90c1c90c9e8a1eb0347c5160680c745460f21,
  0x14ec7c8888e9f56f3290a52911a28b792e8b2ddea4e5457c82a662a4d2c81ac682a63454e45354586a56ed1934f788d5474f13254b155a5a568e92b4755125ca,
  0x2cc9d2c4ad2c62b4b1b39e295c350128ebf8c91bd057a9f28094231445bd4a13e6bab70ad10254d3de21e5da435824154f15a59bb50
           ]) (by decide +kernel))
           (br 75
            (chk 9 4 2 2 5 17 (p512 [
  0x45155c8954c58e3d53ab0a94fa296304e55196707b78cf41d1589bb4455de5695e6b89ebbd1631d07176909ea7d5bd1524f1376a02f316e4f5de5790344ddaeb,
  0xef56a66163c4cf89d742ecf62bcbb439022e4a32b481aed1a172a3274af3c844a7a8fc0d9e22ab92b54a435ea434810f6468e53cae4b32b43ba169e98e98aec4,
  0x32458a50de67ae6bf9330d5b98e0f245c3486a4f3d2867a8911d51d4c90d474c745c5450cf58aab6a5778ef584d710d3d5ae0795994b03778bb678d75790d4c4,
  0xe0288c5481c85de40ccd484ad7c893c1d21455eaa518e58e3ebb20e989ea82a223d62a3c5763e46ac8501415111eb151decd4cc2c4f60f1315a434ad294bb4c5,
  0xf931dde83a2c2e6062a440d16b92ddde455037c8dc81a0e40e62415157a903808e540421c9cb72be7a2bcb316e599f53a167072bd9a790ad2e606223275142d,
  0x41c809f282c0d151df21
            ]) (by decide +kernel))
            (br 91
             (chk 7 5 2 2 4 11 (p512 [
  0x922675a654f3794731c819bc779e4eb44c7aa1a33505378f28aa65e22a4bb1768b09b4c95a22deb033ad4f206ef648f907f3c95a438ac90f033adca57a65435d,
  0x4ec6899c72723a95d2c5d87acc511a9a5745082d34f22bd053fd93211de8d9ae899632c753485fe3fc8b64c54909de18f07b1aae202ef8d9bc485fe819ca3aca,
  0x29477d4c5
             ]) (by decide +kernel))
             (br 99
              (chk 8 3 2 1 4 16 (p512 [
  0x6a92b178a2c6a9f240493d55138e88750ccd3cc8b9a8e546ca69f479a2677a2e2a5348aa07354c482a75fe454d749c26e1aef226f309d77c0ca89ca57c2ebaa1,
  0x630712272c7ede1df0d3cd0b1fe79bc686ed226888ef4751141e42262ed38e363e4899e6b92bb0d8a91b2430720e89a02ff828c538d0d0874d946b92ec38ced8,
  0xbb788a9809153ccff3e451b94a88f2f120610d467f8f64dc14fb4f27247692a889d13a758690d26283a0a2361aa31fc83acc52a0a78a6cfa3fca6d9c4461a396,
  0x939c6a29f290c35111123ec7488a56e51ca57c54819f244ce34ad8a48503a4c143c96257bc45d8bb6292a40e228a8c5828
              ]) (by decide +kernel))
              (chk 9 3 2 2 5 16 (p512 [
  0x53c4f938cf3ae9d650cf33adda45943152a1c3486a2b3d4ac436ce3c4eb3ba2c43642ed7f8f53c4b1946a48f32752c52e428b1725992714b78c34b3b7bb60eaf,
  0x58be3b86f53cf11db131625694aa593d0e3b47c9528dbfd363b45f26c2850744cbb55c9e870bb1de54c6c9e17eaeff51b5c454f13d61679927808f538e364550,
  0xa3236aba6c8a9428f9e289aee9e146c93c44590e27a56a1d7f518793b4b159c343f8a1454f143889325664dbbc45bac8ac4c88a2a1eb571eb271dd330baeb3c8,
  0x448fa10e2b98c953255a41d1b3ad3628cad44d7647490e0486d54bb05981a2aa144d663d48390e828ee64c0d1b101a8a8aa5837202874885721cf18a887406ae,
  0x6d74a3a2aed508469e2a3c0e168728e1e69e77518509e28720e789921923fd1cee0fe1feb280ae44f11a78ac43fab50f030873e4ff45bac76c6d36ef13a4686b,
  0x193aec2c898bb48b4561aa78ad2ed079088b7ca8c8da4e25445aa4fe22cae94f576aa53cf28da4e7f508f140d27080bfcfe182ff2493a1fc40e8f4f265e24048,
  0x45447de70353c21b9b5cd4f47e0675d5d0729e8f9032c4c22029b5caa62628ac3486c84f9b388
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
       (br 175
        (br 137
         (chk 8 4 2 2 4 14 (p512 [
  0xa5f250e1af11554a606c95b94e23a86bc5af3314e239494c47a9db651673d4359e5250d5b830e06b77885bbad07828e53ac76a1253b266a4149eb94f33c5af27,
  0x7d748695178955648eb5a5059ed5c33ea66a8a9aecd7a88d7ab8bb40c9ed5d9309192187033acf14c53b5bc6c59c978182b50d4b977036495121b3d13d7593d4,
  0x10733ce318d76ca4f1414414f55ba0f3d20a61cd4a4a864f4e350e0a23b675dcb76
         ]) (by decide +kernel))
         (br 141
          (chk 7 3 1 1 4 12 (p512 [
  0x51c70d3d53123eeb266ef4390d38e4ef115ebb95b18a80c7c80ac23bd01b2cac38d2961d2426cf247c34f52a63ad86a7acc869c675a23315b9012dceb38e4ec9,
  0x242ed21a61bd54f1ca95876c85455b9771f266eb12ba792b30d03434794cd6e4d63ee31de29ef547d0d4c56e1c73
          ]) (by decide +kernel))
          (chk 9 4 2 1 5 19 (p512 [
  0x1533b3c146794d1e3217ad3c86856a9ab4c35e33d40606193032b6c3145819676b2664163b01758ed6b83260e84c8501475e618681c349ea1b1d0eb5bb25c727,
  0x264280a128ebcc3b509a984ba9d663d4f127d4630ced155475354eac70d3d4b3ccc5859e4b9772a76758472d1535868a9a3a94976ed2dec3a4b24a29ea30ec25,
  0x88a521531d4352164c0d0524288b1d4640d4b5b4f11e2b7d14332f1396224a63aed09f90a5647c8ece4b5c85921ade2c323a62a424f5cb0975c1c9a8a2c1c83b,
  0x98e595455c94558bb45c95290a3f4f09f90b0c2131d4354ba68b5ca50da48849870d90894c751148672c98183b5e259b1d099d93929e47d0d63bc5c6474f1155,
  0xa9ea1c2856121df2c71da43656516c23e4f14d8f13554d9eade0a0e663cccb36b94f4cc26663c0d0d7ca62f11315bb24c371c7c908a77894552c88a1a21c9f56,
  0x6404eb1d64359e3950d4389b5dd6f03998a6c0ca7405862c33323a9e99e868eb7687cd449d998b728b33bb91d12ecfa7c0d11789353b4c9304a52ec5ca129aa1,
  0x9e25ccf8689f7a9f2f118a9a9da4ac33eae265554a56e1e555b3d361ac990c0c2755a4d909294bb4389728a629cabcd35775b8eda7824497305daa7c0d0129d6,
  0x92e795bca61a395354f4c738c2b4c5459322565bb3e1a3bdc6f116678a0230e80a5c4b8ee71dddde25299c34c54056ec98896313e4b8c72ddf2f52ecb2a66bc9,
  0x47735b25de0fe54666b7718999e2f53bd8e10ab71ea6b33e023bc9709ab713d72c14b1bc4ab98e5b8cf82cac71966548ad2cd576784eb94f51ea7284259a1c4d,
  0x176b738cf12ee7c894b24ed1dab76789cadd3516e9ada45254394af23d6663d
          ]) (by decide +kernel))
         )
        )
        (br 130
         (br 113
          (chk 7 3 2 2 5 14 (p512 [
  0xb5ced646d0d16d736191f3fcb997337a431b55e9e40c1f58e5789f205676a8f9529be66b702dc0d7613a379154454b0355c89ccd6e3d50d44d8e15e63cce0ea7,
  0x3cb6242b5dcceeff0fe2d8f645486ad6a7a928fbe48dc05321bd1b4598f99b1c28ceb266b7a0275abc99a9ec7186b7dccdf072ae8a85b7f86f8983ec0d13404e,
  0x1bc58c31a64dea786f5
          ]) (by decide +kernel))
          (br 158
           (chk 8 5 2 2 5 14 (p512 [
  0x7a9a892d28d95e84a94eb9581be3e7aa7c6ba3e76aed019a92786bfc4553922b3357a265252b7591351886a4f6354ca344ceb227490493d93f3309f99be52f07,
  0x76b0c4ca6c34f5286a3ac69f4badc47b46a98b94b8d5192974756e237871f257cce02eb1393c44bd5d1b5d8bb55caba5d463c4e593b5c8f8deb991522b1f5d83,
  0x2a54cd57c88713ea749c53a4eb391ee6274c123e529ea9f4741f5426091f52aed2ecf142534f544ee64348b1aa7294aa91ab152364762686dccde1da5cb94bb1,
  0x5bd33166f94542da7c3e515c392ebb1ea8688db4a
           ]) (by decide +kernel))
           (br 122
            (chk 8 3 2 1 4 14 (p512 [
  0x720f0d9585c99eb719ea741e3a4851d35d1b93d2c90a3a13f1d48427d7252b3ca714d3e4cf8e8ed93ade062bb398587cadca723b072725850d81b3c63cd62697,
  0x1c87305fe858a7266908feb7b1e0e4851d3fd5e132a69dabfade53c0caf5b87527c3db2abfadc8da42ff2927fb5d07b99bc3fe9ead9ae90a0e3fc3256e6bc6d0,
  0x2135c8ea4ec9ae85bb2521242ff35d4e0b35b90e90c0c85abd8629aa4c351d16f2121a2de42ff2930b16e90a3a6792785ce42729394f03679ff132ddcc4f852b,
  0x4351b21aff19f0b13e6498e405217fa167914d3e4a929e067f8679f2a6ce54a8d28a9ca4e908f2207
            ]) (by decide +kernel))
            (br 131
             (chk 8 4 2 2 4 14 (p512 [
  0xb5ca909f27329e76a8d4a1f2cd45475c76269711d9c8af27ce544d2199ae61cb334851d1db2b242b3a58ed19290ccd13b796d133b6ae49ca026ac749cc4dd749,
  0x45218f901121868eb62a03552434f242f915578a027cd6e973327250a1a2aa9f4e486b242be1a5cc2c5161b3b78a0256cb90b976b95d635d1f475f23e5213243,
  0xed0ed599866fb9c2ca59da0ed3d93f4ba98808ed9cb952759cec8aade93c4c869534f86f8998631e16a328a9da561ca50bb521a5bacaa939485ca4854d7ca1a5,
  0xa71662cddab5b1cc30ed618ed638a2a72
             ]) (by decide +kernel))
             (chk 9 4 2 2 4 18 (p512 [
  0xa57538f8b796f76c849095b446dec18692b4348aa9d4f809352430d5190d2dd2735c60927809af73a189ace42d35146e6a8a8ae8df879ca9422d0d2db0626ff,
  0xd7a794330d034dc844259f458f9494e4cf8985790d66d433e4af6b878b1e077323f8795872ce533516030b08966ce618b2b18a5246fbfb2a4551a455730314db,
  0x92aba4e5d98e4d54922aa48f16367214d8f614b8b7a368b31c9ca1244a5cde0b6bb31d9b95b5c59d5b90a3633d49b08cf56cc740c76c6cf94d86f29aaa85cb3c,
  0xc4d6f43078c3478b1437a97498fa2659d9f55cee444abb371f1157cc4d6e434512e4f163cac9aa9299a1231515136b0972975b84ce266f25d2711acf8095eeb2,
  0x29722a45513618f91b096a12e41de9b0d1924f921475f278c7d36b708aa6b6153f0e3c5774b8999825ca5d73678c922276acccf25cb4a6c585f272a96b7c7c7c,
  0xbc35137894d294649522ed422e70d4ab3dca12e4ab3ca38cd9a92b1f7cd24b0a922924ba66d25ac7b5345999e470eda49bc88a93613b8789db732c254a5e261e,
  0x3ac29728ab4a229083ab1d36ed152e52a67889f3c446c346f44d8ec52668e98e2a3354763e14f53c7d8a1f61aa127223eb0b3de272ae4545098998e5dd098f8b,
  0x13ac3b9b3c6
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 120
          (br 122
           (chk 8 4 2 2 3 15 (p512 [
  0x71b132172792be1a53cc39488b51c86ccd3b20ed71318196586ab6420ba2e4ad2dd161746b4ec0e3a18a5c9e48f31d213bc99a2e2a9715a9ea56639594a62b13,
  0x32a5bfd87a18c713186c1e7652cc73be5671c5493a922c2792bca39de638a331d33acd162a9c87fab4c398854a9f7394c2c5191e5b8991f48fb9903a594b61a6,
  0xc728aaf9584ad165788b2bd1b0706f83a255b211391de5bcc4a394e93867a9c64d748f7324e554df9b14e50d6e63d2e071d2ce4596e5ae0e9dab6ff0c749f0e1,
  0xa594b99a6549296a727a51e0615256c0e6271cac83844a0f7315d819bd3e20e9f33c41e1a
           ]) (by decide +kernel))
           (br 154
            (chk 7 3 2 1 4 15 (p512 [
  0x69da978189ec0ceb3bc31ca7819e676a1a265de97c3c7c316627c91f3bcc58abfc5d9217f9d640d8699c6c12acf3be1a7f9554344eb0d722377340d515567b11,
  0x13a9592a51d1d63c34f335ceb1166a93a5c8b127b152e656ef07797f3bec6194ef4ec34e381c9c176ef3e663210c523a8
            ]) (by decide +kernel))
            (br 158
             (chk 8 4 2 1 4 16 (p512 [
  0xa41e1a2dcef41d392262b63a9799be44b95950d1677ae622ca707a99a34897c87fd85ad566ba22d1f27cf315258bbc2a54e61abb2b6a959444ef099acc352b15,
  0x5d1f46d0799bbc869522e52a0dea730d8a264c36a8d58d9735751161e722e7033fcc3c1e8b2b116a88a78f9132bb29669aa3363a3150716b544cd98c4d1d9ca8,
  0x1f5b99f1d0a2cc54d81a36514956795e8f91b4cdae192939ec9116e795a4334875688b2bd2b552666f83c347fa1a44488c0d07a79273351d35488d3d5d4c893a,
  0xff41eea8dc4c76c7c2dcad2a4d52460e2dae667c442a5
             ]) (by decide +kernel))
             (br 142
              (chk 7 3 1 1 3 14 (p512 [
  0xf4bc34173819c76b538ada78cd618a92870db282dd5a61c0eaa2a4ad0cd2b4a981d542a50d51e07653a9aa8acc49889d22ddea2895c34569db310ca97819e6b9,
  0x14d1ab5d2a4f90899c6b749ca74ac9f2531f819e6ad13a678cf18699d354b516d20ea9d888a6c0c93a0689a74a
              ]) (by decide +kernel))
              (chk 9 4 2 2 4 17 (p512 [
  0xed55baa528b0ed7590da186396f431daebb18a7ba90d669e494d46624e4cf4c51510386a9212f0745543638a140bb43cc996aa2a76d3c1e61a88a96a8cce3f45,
  0xbe863b4354ebc39bc76d2c8ab8c8aa0eef0c357963207432a58e3b59f0d95853c354d242ed1154360e435f2455fe1ab653b51520ea19df0d2f295be6c62e76b2,
  0x2141bc9781a9c57b0c4b5911648992a986854c1d0d21a94ccdde15529d4f83a9b212aa85ca47784da5c25ca3869ab552360f11568cf19ebac0d272c63fd16bab,
  0x4e488d46269724218b2166a228a9da3b5721870b222aaa977520f630c3858a7584e320f333c88ad8579b1894aa95588861c2d5352d5e1728aa4307b18a10f28d,
  0xd33441ecaa6ab6ab212b69dabaa199f11869034544853a57a2b0d0f35c9765ec9f57aa22430d4ee1e3e1da8acc4768f94362a4352941e068b26257511436069d,
  0x418a56c8494bb490c5490be60e20e2b53142d156ad35de23c83abc40d43b2cc41e555839de3bd0722e631510b768854c9865254313a4fdaca6a8ea19e70e1929,
  0x2750d4e5254b99b169a22aed0d78a98aa5aecae93aa903ddceca41e2a62adc30695c0ee68da96c307941d49c3895c0e96a724e264ed83893c0d1346d6ead98c3,
  0x6bc4cc8ab290d47aad2e0e678a72ab274ccb294e57916bad2c5851bb9b3ca5a36f9a485894f07186595552e4f66793330c93bb6922c62a852061bd4352d864ad,
  0xa794b99bbc35d1f0ff2dc56c7d118198f29aaa9ab296590bb4959134aeba3e44abb6aa41c3e65683b14aeb56c242c9092a63bb4d598c54859de3bebaaa9552ca,
  0xc79895b2149c85903
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 165
           (chk 9 3 2 2 5 20 (p512 [
  0x884cc0ed693c354f988ac95593c3692424a92069715526a04a48a11aed693a130d8e94f081759de7fadc72a06b79ff5190c1c9a8d7514ff8a90941c7fc5642f3,
  0xd85bc345ba9e61c6caf9581665bc36064ae3657bb4c322b4f22b3394877977a496e989ae8dc3501938cf1aca38ebd49ca2a5e46a4a181a77598692b274e522a8,
  0xf2b19d61da31612b7779ae2368d54d097f822c7972adc4c4c181a12ff35e1b2b212999277f92b3fe2a435273ad159a8af8ec04435014e53153e0629e98bb4c38,
  0x61b271af1f12786a07297782df03426ee939470d47dff4311531aa198b50d465dc35fe939ca46c892074f20640dda9b779d611b8aa525689d8ec0e3f31161b6a,
  0xc34eb24251486c5456d3444a2aa6b9460bae066b8ad2c284d34eb212818cf56912b321290ccdde424eb88886a2a4da34a6d4cb77fc7c3b4535cb1f3ae0648419,
  0x11b05b9828a9ff7332e2ddde9b8189b456760ed56d66ef8d8779830324f4d24e47533bbd243fe064d69a2deef5556d1b56
           ]) (by decide +kernel))
           (chk 9 4 2 2 6 20 (p512 [
  0x19bd464a45bd5ccf21a4a52f33456271d095a6235bbe3a8aa3e23b6b4cce5252ef83899bbe1621671a8633d0725ce599abaef86907455e65744cabb0d53dff21,
  0x363e13a56ca4274a72de066bc36264f50d8090d9a871c550d1815163e93d2471ce477a0275cd70f330ee10a9761d9e14f034063e838a98a89120276c1ce33ac8,
  0x7312e33ce342e929dca53d1c660c56ba2ef275a42ccb747e0649dde71d6501132539861823ad756b93c468b0d0c1838768b4c1cef3aa2a7aca61a4a5033be164,
  0x983815a45a52f294f456607357693539507b589d304af395016186191b0338c3951a4aa9a60ad7294f5018a847dd4af5ac76af220685bb64f4920701ab84be25,
  0x8995749c9824c8eaaebb53d8a88d3b5ea0e33fdea94c0c76aee17314d449dea85a3e8ac04b59035bd53b6aba3acff4062a569159e8c54066b112264b8518e2a6,
  0x15a1feada4a87031d6578ad41d2f1f18615a234ad76c0ce589bd430d2a51454a567292a22ce562ca45092972a5739469073967b1514981a3ea2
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
private theorem c0_sub_7 : ClosedState 218 (0x2000000000000000040800000011020000000000000000000000000, 0x88408800000e000000000000000000000000000) :=
  (br 125
   (chk 9 4 2 2 7 19 (p512 [
  0xa4649e99a52e0327272eb77d1c56d4f34d055787ec169633e262fd0544e6626b5b3fd311e6ef1deb39394f3fccd3bcad1353e4ce4ba16bf0fd8299b3d2c68ea9,
  0xb99a8e53e60284a1690afd2e394b1935b5abd0b3fcef938cd3fc72c4d239cd9c5d99e58856b4d7e6190b2a65fb349f2029ec15f210508e36672456634d2330dc,
  0x4d1feeb4ce9658ceb4cd9a296cf484bf20a9f42cff3e5762c21ad1229c147c967235acab404a7955396c294ad67eb0c66a12ef42c7694d7c90144e6a90b3c7c8,
  0x9d6872ed27ad8ffa596f48e66ef09f8da663e49f123631715159f1b5d8b1abcbf668729592466a9e891a689f5dd8c4f966d32033316fa6be52f5322633ca9ad7,
  0x394406c6a7824466d6eef271fd8625e46334d38594f67acc82a16678b92fdca294415aa78a5df213349ec6adc1493ac461a667295abf9a90b3ce429f29a9a88d,
  0x3cc63
   ]) (by decide +kernel))
   (br 153
    (chk 7 3 2 2 4 13 (p512 [
  0xe42656cf1fa80b5c9e92306f4b89759d0ecd809232a73526b455b61a2a667be47cc7612ef1f243a964250daf961436463e482a12295f27d71956c70cfb398f13,
  0x8a7caca62a918a98a46f10e61bd1a2854a48d5a1572b15a528a69f5bbe47295eb094b1cabf6183e52eaf2e53e95bac2473d405f27ebcc455f2868f948d09476c,
  0x26a9
    ]) (by decide +kernel))
    (br 132
     (chk 8 3 2 2 5 17 (p512 [
  0x6eb161a9886abe866985dbe49f17669a4f2b176b1a4f4371a263b5663e4ff1f34125259a57611fe94d0dd63ad2b0eb86a9276a836116e2959252d2755d0ddf3d,
  0xaea14865658d57a588749c3e4ed4f9fe5bb34628b7afc8686ef0c750e16769c7131f21f3571fe94a26cf1f32343867be4ef2cc9f4b84e9aa1e5214b98aaf2fd8,
  0x4e9aa679828122a9f7fc341a65d98f4d33dff2109966905555420cda4a96af17ebb56be431ede829763b521415a6809f267a4eb3141669210c5b799ac72ee162,
  0xd33f460bfce30c119b534ae86699052c646534d531452a02fd19aed8595571b1c63a5249c
     ]) (by decide +kernel))
     (chk 9 4 2 2 4 18 (p512 [
  0x62648d086c1501a587ba9a5c86b8d0b8987310c809fa3353d4f96290d8c50d13a4a6a6b8589ce56404fd4f53f27798e5474b34d421c996a99af93b480bcdd6c3,
  0xeb4f90277a4335121286cd4e490d1c97528ea5f9cb0b8cbb455a4e21d3e90a564b839bf4f91ca32a3295abd9e48c8693e8dcac8697f350ab4a56f46d4244be5c,
  0x41bad7231cff075525fa90d1458a42484ab2e4a18da9485c4c77c5479b96621cb053cc52a0aff252ef9e8eb0afd4e3679bbc668cd2e54a51ccac729b2122a2e4,
  0x54282cf480a1672cc5f3410fd416162c63a2dccf396264d42fe16899cb4956529aa92b29549554a1a2a9f3bc416c249e5631dfe77c2c779ff1b16142d6693c4c,
  0x2ff2a66992b50cd34f8959f46f54c0485ace0a3ad352870b1a7053cdca53c5592e3eb35353944cafd0514d285018d9ca858991f50182d24919e64c8fa354991f,
  0x78ef3c966c54743149d63935799d71311e8d9563e9491de7d54b3466afe0213259c4ccd4844059a62a434519aa58593556c4e9322e53d8a8c518e95d269a1bd8,
  0x7a27ca135e167fa02f30f342e4e638bf7fc4c50dfe799015790d4b8ff93856a0d135fbaed69914377a6a54899898d73343eae4314fa77cc4b89533d8aa421e47,
  0x3e48d1b50c8da2a8d6385fc04ad548ff405e615363bfe2620a9ea736310d54d016392b54d5f431539395e638c7a183995e4b9f2d5294e56787c8df05565af0b2,
  0x414c52e4989313fd4c4158e8dcaca6c848aa36f922a7cb04828acc16567f9059093146df2e3176535154f915549f2d71a6599ca7cbcc40a3616ed32ed
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_8 : ClosedState 218 (0x2000000000000000000800000011020000000000000000000000000, 0x8c408800000e000000000000000000000000000) :=
  (br 154
   (br 125
    (chk 9 4 3 2 5 20 (p512 [
  0xb22289d9cb1a7644513b3aa644d712ed63bba5d9e405197789f27aa9405052f71310f032c6446ef19538ad1425da364eceb69a7c7e99aa914e43b9454c8d7f33,
  0x7aafac23551354cf933b3cad99e4fafe8e09f82bfc40cb3b1ab6ab15f4f97ec393c6c7293e41511336ce4ecf95057748c549561dab3534b97756e4e3c4b92bcb,
  0x6898a3bf503484ffa98ff13d2b4595f95e272b3354bf53a7d5317e5794eb19db4c2ecc927a8c99d9e4149f2acc357ab2334c3ad89e962d311e4fbe47caa482a,
  0xc14416b6a9d668a4455940ca3c4c8caceb19c889d9e4227cfd2ccf344c79c864ebb1194153e79a721614fc164e3ccffa7947415624444f97f4749c5860affada,
  0x8f133482a0367202adc9d5e2b30124e3493e6a89f3570a8920644d0593cf49395ead539531572727d7efd1ca4fa0a2450513ea781963222cd59d030b97e99a8c,
  0x257d8781c8413b19588adac9273ae2615b5929e56a7688c8513629132754d72875c652976875c651349d9b391664168a1aaa999e8e15b515142e4ada8a8b974b,
  0x949e8c5ac9727fd360a76903949e32729a5357e4e9615fc9151c72afe3240e525654d29b272be0a0ad66bae234514f2fec61d7878c9e689861aa666d9ca73ae2,
  0x1594f4a6c14bea9a29b61a3a9c899ca44d7e4e833567516053d2
    ]) (by decide +kernel))
    (br 97
     (chk 8 3 2 1 4 15 (p512 [
  0xe6b8cf3e6b2244cf35d622452b6696133ced3f46ba9e7a2ce4059e57a5cc9759394752b71a2723256a391b5493e22b575456f4851b7c8a0c55d6729da67a02bf,
  0xb9728944b89d3954ea98195e2228720d2b71c1439475a9cd781a0a3cdc680c6480a0a44cf91564e8ed93876d5ea672a03033ad4e10572c0d133e4ed6bd0454ad,
  0x2671338ceb167032664e559486063f44aa43272b7336b901579c6405d7550fe2e4f93944ea5672b3c6b9f2959caa71667c87ed659e3e4fd538
     ]) (by decide +kernel))
     (br 160
      (chk 9 3 2 2 4 17 (p512 [
  0x5512c12b64e40d1d4168a31d152ad05998952bc9b0c6872a68295756d4354dfe9f1154c4b350aae36232b92b51d9c9534f466c0d0559e4235d271ff214ce26ed,
  0x8ceb3cd2389b343055baba363c4e33e499a066baad1313e2af618a952ff9e827d2762bfd0322a54d43538dea166c1466a7a82882c653120a7f96664d5e2a5244,
  0xf128493a42c524293c55fea70ab7f8c52ad794c62a2ae421ff155f89d8e8ab1e691c0cbf5fc46e7aff378255e250c0d1928a93a724e68690bfd4e11b55bfd1d3,
  0x65d8a95a8cb167a44d030d781a72ad3163a35cf92fd01729bc8093a8ea322ace5274ad474f1564b14860640d0112e7ca02f348dd62b5330eb4e95aa9c0503898,
  0x10e5fc04f148421d3a7ca7a90b1480b9432547529ca62c5428562898d78097f1d22680901485728192144d8a3fcf948c40e2a8c95a5fa2644d234adfed509195,
  0x89a06ad
      ]) (by decide +kernel))
      (br 118
       (chk 8 5 3 3 4 18 (p512 [
  0xf5157f90581d4c2bdfe818ef4e95ab93ac4acf646b1292aa8d21af5f3fd55a9a3a29d0558a471313e5c863d1458c54aaa0a7eaaf2725618dd669a7cabc85febf,
  0x3f1990ab44f4f14e57581a1b1d19a19b0554d4e415154c4f17f8579fe2e4954ef0ef1758ff416aa22a284cd4f98e48662ff8c863a0cb34cdde2bcd73bc8192c3,
  0xfe46d67531033f53ea99532ee60d0ca9b1c2bcc7466c24ea92ff828c3abeaaa5463a9305b391903a2045d085429da567ab911bac8fd0ffa993ed348e7a3fe321,
  0x166959e9ec3360609d7e9fef157e621667fc151b45542414b3a5457b367a3ac558a75952467a6c64cf61a0d4c743463c16329f2b29e866aae0613e4668eaaabd,
  0x72a7b230679ff494660a434eb3bc59d56b2
       ]) (by decide +kernel))
       (chk 9 4 3 2 5 19 (p512 [
  0x290ecf48c759fae344d7e29c3351d5590e4fbe4918a57ca06e346d13638c107ea114263976f124286b2464c0491878d5c8735e061aa9735e1a47592809bddf33,
  0x3d33e0626d4da9c8c27b1179a02d318258a46a99f248d76959cb0520a75c4d4e464f11e2f94747896b12ef31372312f53538f33c4e54cc0d1b207136b86f29c2,
  0x54c837bc455919324bb3051d5ed2e25d0e394959128ebc4abc8d3303678eb434bb3cc819e6c52741e2cf39553818f388a031924279b240f3b0be4fd9e99e2df,
  0x903559e7278992710179b4c79a0290a06958cdbbc64bb939b3a072320640ccd4450d19e2253f47789275fdadd6a71fa808d348d773cdc625dd63ae562a6f9405,
  0x33cd9533cc77e8a9c0cc715350a77638a81abfccf34cf3a2881ac673799193d5bcd3324a39033fe9eb58ff63bf49d9fe34e471519233e46b5ce4649a72110581,
  0x9206aaa0b430ab16cc3cf55381d3dfe4546acf51d13d8aa228e8d53147e93a88a546aa1ed6f132447607191ca6a9f321798bb2c267c0cf32065662b3d1f27990,
  0x899893da7bc519405562750d07b3e6d6a79bc435e25dcb13e52b82a32ab19278a328ea5d9e2ac225565869ef113ee5a993b15f4552140ea7052a654e0690a571,
  0x471311d809ca79a1a44c86a029faf89e8ef2c59b0314215275d85434ac342a36186a629d21b1178871a06ab8290549d7f6b1921bd4f34e0a8c8c3dade25549e8,
  0x1577ca43031f31544481c04668abcf5214c606718cd4ebc45655149e7a325435658a51557a4a030523a64888bc4c9a1bcc7f84ab1e0a67992242ff5fa
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 142
    (br 137
     (chk 7 3 1 1 4 15 (p512 [
  0x74ed2953d4155a16c71f26a89d206c93ad4fa5a4640d86a0ce49899e6b9054f61a2dcf17c8c316e78be4eb4087e9e2649314ec0c64bad52206a77289dadd8f33,
  0xcaed30c2de065dd0dae88d2c2cd31a89314e931152ad53c8aa633d538819faad0c381a2b3d6ba1648cb77984c56f03136fd6997f5712333d4e5fbac26606264d,
  0x1412a73d14f69bf416f5fa19fa5ae621
     ]) (by decide +kernel))
     (br 95
      (chk 7 3 2 1 3 13 (p512 [
  0x69caa9a296d33e5234ccf78bac7e8f6869d610930e56fd212eb4fb8c639d6425ca3aa0a78a2a454ad3adc6f9101aa9ca1da9f205673968a33de21e30d7198f33,
  0xf27cc315e63c8c538d52e5ca2e58e4fbf46393f01256a284f98efd18f09b18c327cd31e30d1dac793c2c33dcaaa880d564e19b0d2b446b94918eda399a8121a6,
  0x25cc
      ]) (by decide +kernel))
      (br 88
       (chk 8 3 2 1 3 16 (p512 [
  0x23b54113a56c25562c64ec0ceb13a86cce46ef0af86a929e94d0ab91d555a14256a6463a1a6bcccbc90763a9d1a2068598be46988d1a678bad493bcf94a61aa9,
  0xeb4c9b549a393142cd741ceb1fa75c0c66d24de1e27d5154926285465da28eeb2dca4bb50586a7c5793e4291e215223b53a10a6f3b5424cced468af26533435e,
  0x769fa7f4e94e434a2a2aed41d3210d789fb0347876a068399475455223c48aa0e6b94f032ede6b30f323d66eb0fea48f33c483a6259526f6488ad28519332a08,
  0x10542a8491264244995b9aebb2966ba6c5cc547eaac40d4e579c64249d3b478a44435e2995b83f858ed42cfd55b1c639e2768fd31ced145
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 19 (p512 [
  0x8de2aa9fa9d1f21324edac57cacbba769f5b98ee382882c04eb1e678a0a75be4819d63e4eb48eaa3c5239e888bad23a2c3440d2b79a0a7e9d62bc9d77aa59b33,
  0x91036a86bc0cbb4f8da143033cdca24655c0d522ed0d42484b25de395f23f4e52349f1fa72a1a4f52b54a32395724c98ab718a78b1ca595331df2789faa72d64,
  0x27de255a470d1de48d4bb1aa251523839233be1a84d2455a2a78be4286068a956a99eb3433e9e395da35d8651515538ed454e583a22395f24644cbbc78be59b3,
  0x2843b4efa4c665242448e14355de63c043bcf33aeae3ae9749256819d677aa68240ceb3b454a74c386d78d44554adba98a634f17ea975745662424559b44f9de,
  0x850ec78128b67a595548d09a88416c6a5d0c2de3288d1477a0b4d081aaa0b5116e76d264e13ee33e50b3bca7a0a991194f96e55a9ca5a9ef10b3466aaa2bb676,
  0x2aa6b55455b8a1538b978c0d0141e821fb093c4819fb5128663d15c7050ef38d07a4a468a981207193c48ca124560f0559eae5e476ddd8353478a324ed6d67a2,
  0x4fa8a13274ee8624f1952483a4e5cbf53b40486bc68a0894b982c34243e8b761a745ba6467af6a3a7c33ea6f91327cbc427545729e23c51aa741e7a2a628655e,
  0x19274f1939092e68aef24648cc975ad678853c0e868894177aa4789caf92320fdaba12d50cdbf6af0b14f07a485469e5cbf51542d099d827d5d4b5246bac70b1,
  0xc0de615ec375acd151b486a32699035c84ba13191e65bb4d3a33d2334c67dec9150883bad92e512775a06245423792e46872bad9240ced558d5435e29f119849,
  0x51481b549d078ab49d819aa1ae53
       ]) (by decide +kernel))
      )
     )
    )
    (br 156
     (br 97
      (chk 8 3 2 1 4 16 (p512 [
  0x38a92b45521a287ca2a6bd2d21325ca3ecab76d04819ca7d9da24703524ed18a6aa367a42cd5314ed1ca629da9d2067692b47908954556248c76c8485cad9b19,
  0xfa6aa2a4a4b976a54a2a2a76ac60618f7eaaabfaee566ae2aa72bf501b3c0e6659ca73e5297587eacd493955e0fe58c0d0b334e3202eb95c8c7da0619a91be50,
  0x2c8aa9689bf485a0214e67952c2ca6061833d7c8539da952e4af99ac590889a8f3d405ca42c7698b213e480b955efb0a735c4da8a3b4e59eab22e62a8710729d,
  0x1151db2915e75c4476c2c41e435f0ed94d
      ]) (by decide +kernel))
      (br 118
       (chk 8 5 3 3 6 18 (p512 [
  0xfe0e888a534cc90ed9cba9f6cd4a84ae55115c490d14a3b966251d115c92119a9511b72a8747446322552b3bc7faab89166959df770ef8ca06b10b34ab36473d,
  0x2e9251642454a2bc47f8ff51e06d344488a9b2398d9c163494552122a2c69291d34555ff2b8c8fa2cd494554598b34a3a2264d1129642555ca3f692243294443,
  0x4548e62235152544692b2b7eac412b4453b338b7ab278a226738ac275d552ab8903444a2a22f12222bd2a40aac4acab4a96207d3ad2ab8c0d2bb0c8d725554d5,
  0xa085798f1940e2a4ecd6cc68b2122a7785c9d488a2aef2529da1688cad2a456435928a4acafa4749242484ef7da0f4d8c8c7246ef2e50740e2a1478cc548cd55,
  0x3bd155d519232919f6e523281524cd91157ef6a484693f552467fa2257c54ea3be76206a7a77154a682951975ad958c992
       ]) (by decide +kernel))
       (br 102
        (chk 7 3 1 1 5 15 (p512 [
  0xc7cb1f15062abd1b8a95a3acaf15efb46cf1778a2c04f995a434111b778ef998ff1277792741d4959a8f4512377a433d7d923484ff53890bfd8e28691bfe5719,
  0xb2b603454f5de202ef478ef485112233d3f55efb1de7cc8c4c9f6444fd9da9a27af93be473327691891c1ca893383cf54d7c899c1d1328afb908eb41d2395a9,
  0x1112aa237079e93d4acf94cd3c859f2255fe1
        ]) (by decide +kernel))
        (chk 9 3 2 2 4 17 (p512 [
  0x1cbe972f390ace94a0345729214651b394b098a729928c9568da1c629ca48cffb0af255e32952c2b108d40e427787d2c6aa256f20b15097355b396780d362b41,
  0x7ca5a7a3cd2953b949ea0e67a17491ca3967aac962af7ebec4841aab49d3ee3294a022467994e7d963194a501a688c9922b4b9bec8442c859664280d3442cef4,
  0x51e329492990cf44652144e764391940513a38ad94a9dca3bc779ca7ccf54b10781a1652e3288a542ce169ec8452d479ec4d8a296cf04f2c69167843d1d4f232,
  0x7ca9e94a324655959d294a8ef40d624451953d4911b5693aa4a0687a2840ccea8be4275df1911b4915b119e82bdf29507cd36168da32276a6df494dee8b2144c,
  0xcbbd646aa2a5252a54ac47e9750ee2a8088acf4fd3549d81a9233cb721c9d72d9c566ce51632788d57ca6239602ef10e839623953a40503a6b1e473314b3fd55,
  0x292257a1c455fe8392e81a54b1468d520672cf47fa07214ec6438e0e81abe8092152c799fac92571918aa2bc478b1e22223673f51331d213be767c857e8a98d2,
  0xb294b54959aaa29fb117893d44c9dab4a2a571129e40ce546ca472c84469fe819fb1564a9c8aa228089eaee58bf50181a93231aa728e5405033fd5a277211117,
  0x21405a63fc7fa7672d55478a84ae22f33fc51cf34ee2a80b4c9e9f2f14cd3c95a8e48513889019d8899e6fd40d01a79594a56d28ebcd155524244d0794b147ea,
  0x222e52067fc5489bc46a93b44559aa88d20ec53547ca92cf9e87eb952b227031cb216489541d0b1e313206b11cb
        ]) (by decide +kernel))
       )
      )
     )
     (br 153
      (br 119
       (chk 8 3 2 1 4 15 (p512 [
  0xb9e6d74d88acf5413cc8aa02406b297202d75795919cf91ed0121a8090d515414c50f4d638cd5353d39531274f122aacc0457a8b0d22a86ac2c70de79be56f23,
  0xb0c59e89ecee1af909ec25215067679a034d1f2809e6534a0a02f3938f3c3bec455015c8a92b53a0dea51ecf23e519455823cc5c9925495a43531b3a5c988ad4,
  0x4c50132463992ed3c48090d4044c56ecd2c45154184a3280b244cbc6c218f458d9e73
       ]) (by decide +kernel))
       (br 99
        (chk 7 3 2 2 3 15 (p512 [
  0x6c14f112323819a68dbb427d7257ad69d96ee513e29b2327e0a27d7f01115aa91541d9a524a0a8501a6838e465bd261a2349129b0127d56f90e34ed6e5390f13,
  0xf3112044cadc266224090e5ba62e340c8a94558e1a66c8c5f8b12bcc1418ce4ed193c56e246464c48a895a
        ]) (by decide +kernel))
        (br 124
         (chk 8 3 2 2 6 14 (p512 [
  0xf25679a2a33552b722ad70a781c4d56534ab8d853b1462d451b78d045059a56a62242814c440a6272d84f3226d54167a2eca712eab46c57d57030e59ed4e9afb,
  0x4d49818bb08d63e765babe9f176afc0c5bcadc74d0d54256e9daa64545da56565774fb8e7a6684ade49ee3c16f159eb8e4604acf4de52c0cbb8a9c5509535c6a,
  0x5262f181a3618655abcb70bb4ad5f053c5c7530bb7ea2a1ae83d8d519e886c1cab828c13ac539554f4e53893e473b0a95bd4b9ea36908bb27ab713e95aacbbd,
  0x71cf44256321278cac3f5c683a7c50aee7a90d649e83ae930d4555e3cd4e2a413dd6a71d89e94e789cb313546ac56072302752e7a90827c8d2e7893d4c44f59f,
  0x14fa8a122aeb7
         ]) (by decide +kernel))
         (br 145
          (chk 8 3 2 2 4 14 (p512 [
  0x609f030fb3d6b8989194f60aa5c0d6ee5033d3b317ea028a82849775c0d0720a75a06f135c569763f6aae386837c1ccf35cb70af33e0e6bcf47e9d67dafdcaa9,
  0x8621a6c7d9e26b9e63c4c935cf34da554e1f4f154482d250d4245161a84a32809e6815bc0c57aae524eb868af4e84dafd071d8fb087839a6af30ccfa98abaee0,
  0xd683955324f138ceb9ed9c5784e698f1718eb3c4698f1719d73d456ce950f11bd5a3cd015c8854151532475dfc48992295768115661a559e22af36b90d4145d9,
  0x3b136d32bc84b8cd71
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 19 (p512 [
  0x7dd664b3c78aad1315e89b5e1a2fcb71826796eaf19e5bc6c1af21c1c69a9d3eeb1527593d244c59394efb27ad744c44507b3883a2b3d223214f8d35bbcdcb3b,
  0x114d7d9ae67849e0a53bec75b8d154f89ebed523c4fb798f134d010c1334de5397e2061225c75a2abf20eb77888abc55f52cc97e907828ad80a7c4195e55441a,
  0x4fa5646606e505cc85cafb7991505c9e3714f9e6b710a4aa2a82c845ca3620ef35786f3ccd35b903415862dceb3ed7e6bb94829613cd075b8eb5f9076bcaddb4,
  0x11232909f6728e5af92b2dce320281d7c80a56446bed31cafba6bcc55a062dc464de5154f032f6fb729c616f0740de211924eacc852b83b54c54043c606cd16e,
  0x16e0b93ca7d2e959a64c5192a63992e5bc352b768b7809194ad8617e82d7c27d15a9abef17188c992b3a429f5dc64b3cf175898d9e26083629da55d4c53d7df7,
  0xb67a57d3662d356e5351514ba6b94a9bc54f0334c13f6d336a618a5ca7e9a27e362cebb94e8cb3e0629c8394f7b72bec4351581c4ca6a068a8839575357de2e3,
  0xaa22de034d236578b9314b790d645c94da48a4d36562ee3212f5324e849daa4d3455ea6a6a1e7a48478cac789db3dac895b3d3d64cbb99e9ea575921a3950d3,
  0x2bc398fd6193ebf13e90a5c4b95f4b16e76a1a9
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 97
       (br 152
        (chk 7 3 2 1 5 14 (p512 [
  0xe2467e9f7032531b1f6f99e85326d3d3f4cf35d23152bf89b948597e55519668f97290b6296f46d3d514e576c848c8fd7687d608ab3ce8252e2219303405cb15,
  0xcc0c8c9fa445013f4bf3f9011e71928271afce62cd194450175cac3f475214c5819293f636f92525c91a64a3229dd63b5f62e51946d113257e33c5cafcc93cec,
  0xa2c0483bf44aa8a4a5237e87dbf6026284fb35718
        ]) (by decide +kernel))
        (br 148
         (chk 9 4 2 2 5 17 (p512 [
  0x11da72afe8b671ca7c8cf76a1275835d2a5b8f3033ad9239475a374552e8216266c0d1b8c8409caa72c4a9119b6c6d4b5f90716391a828dbe48cbcceb52d5f2b,
  0x8e553c93a435557c4ba4f4b1caa3c0d239e84f507a48a5a54cd355422dd730320ea5abc606d685c9e8240d2748493a974f29250cf4849c685a06c90e53b6ab4,
  0x81b14a89c69564862cf4ed7d8fb5fc84729fa3ec8151cbf48e7a424bf8689ebec86a7b236287d3f50d0fa869fb4b1fb1b50be420efb324ba9374b8195e60cbf9,
  0x232e5a280ca9550bec7d96ee535c20f452dd226bc8c6a9caf39e84da0eed3550914d305da8c8e56acf44ab36830317e2367a254bf5c91b50a22394bf86aa4848,
  0xe85d25092170d578fb10751df7498d8cd3b50d75acc254b39190d648a4bf5554360e4354d8c83abecc9b68e53f50d16e83bb5363344b919489e7071da8ca129b,
  0x10738c2bca77db947d8fd41c7d9cc7f54d0d93849e0
         ]) (by decide +kernel))
         (chk 9 4 2 2 6 21 (p512 [
  0x31e688bac539ae798a3bcc59b5d2e3cd821e6a14889712ef35bc0c206fb3960a53d43798fba38eb88a7cb1a0a7689d394ed908eda9d5c909033ae4688b367b19,
  0x9622516065ad437995f534162f381a167338c485e688bac75a06cd1e675abe5619aeb42ced38c39503aba9655dd7419191b10949d2159aa6fb35ce3050c9d66f,
  0xa299a67abce30bf254af9bc40cbf0f9fd4e41bae465553d484e318a7293d84d4435d2351ca781d2c81a4282883c15734520b01a0cac75a0e242a2bee0aa38eb3,
  0xd4e7f20a79abc82d2c4855e88a96eb6491138c71c6c939fc14ef944509aabac4a8eaa49c62ef078290588abc938ff0b28e7cd2d7e14e6b9bc7b1599ea92a29fc,
  0x8769cb0338ceb1494055781a96759f22fdcb090e5819d73d91d040f2534f96bab22dccf4fcf44cd160629d1b8383f507075787f1f2af71945166244835b855c0,
  0xa203054545360aa5d8475afdca40ca984fc16065f8d7a5be427e0a909e6fb1aa5f9e6eb2065d6428390382aaaed103425f676a866b91579a363ed8a41572e59e,
  0x6549ca9f14e12272d4e1275872d4e42f93cc54d8a66c45477d8fb0ed869f30322b4b206d70d7244f95260657b94434e581bae473d28a1760a52505485da3162,
  0xa6adc5b8de2e4a72dc4ea85fa7cb5c7c9da5b8de9f81a0e3e5c61f2e30f9a5884d0c84d2d3eeb28ee55f88dc1c76c4ce3648e557de612a297275397ee540c29e,
  0xf32bceb1d6bf52d051c6a1ab62b6a1c450b5f8acc2d0382841e37053cebea590752df745236a995f1bd274b81f489b5a4ea91da37a9c
         ]) (by decide +kernel))
        )
       )
       (br 125
        (br 158
         (chk 9 3 2 2 5 19 (p512 [
  0xa14e5593f5113e679570982be4559e24edfa93903394c924e525fa49e0e892067ea860a284ad1232ae06fd3e4e59484fc1cab49cff1fa72ca6362b6222b642a9,
  0x59cee2281d168eef095a9a76558b1d34f39094b988eb3c4ab0c729296a6aec81a0cf32127fa7d8a44d316a890a635520e41e12c5356a248c84a072935484a3dc,
  0x3ba39050bb40dfa75d1646e519e40ea6446ee59cc98d5586c73b14db1bcd0393929084926ce66d4cf349c78a12245092ae4f3b4b875dde462067f0cd4ee33270,
  0x668ab1929da55030af29ea654dfe9da069f62c8414e2fcaf50d860a24294ac6a6a27277988cc9cd31aa54c9d35531b098a9f9d88397f053f5313cc94d9c4653f,
  0xe50922bb252ad6790529c4b902a48ad948cf29dfa51ec345918a394753a4f0541d3f0308725eea648b3276f327d4a0a9a7d13713cd1ba28ad3cd4127655acd03,
  0x14b18a66c9ceb0bb3164e75a2676a97293f42ed3e55c14a3c6ca6a0e82c24112fd578918d90584b3c7695a51c970fd356529112
         ]) (by decide +kernel))
         (chk 9 4 3 2 5 15 (p512 [
  0xed013e53f4b17e79a76948ad7cd451b728a3c45293fc91afe8a1764a952a72fc76bbc768872edde8397ea4d14f96683c94b852168dd14a9a76e514a76b364331,
  0x7a4ca5117ececa69fa524bfa28fd1caa2bad939d8b3b94849ca77a5345a0c8c8da968988d9630794a02236ed7794b41ca58a5ab65256646fd819077c9130fd4,
  0x4150ba0a53090b95b4c5a6c85ca0b3465d6939daef48424eef4863288b344656390c14425535260a119ba9754d909217590542484ab521a59535fb968a216e51,
  0x3a6a54b376aae8211981d151114b3bd27aaa9aed2964b956fd236f9226e5a3ca493877aa719049d2a52c6642ed3e69a29cf91932149e0a52d0553429d3a52cbf,
  0x103829e6cd20a4651b52e9aed10b40e0a2ccafd3503909e74524e81a42484819da72d555a5f54b48479b969e3fe323957e2cf0b1de819ca59aa6ed35429d4a10,
  0x2fa5f881dae0b5524282905a7acea8a974d
         ]) (by decide +kernel))
        )
        (br 152
         (br 76
          (chk 7 3 1 1 3 12 (p512 [
  0xe3c478bbc5f9a6809e2c70f1769aab3192296830336878bb4cd1a679a76789f4b1b164229501548a14ed4111a7691ec9206638cd54aac7f99abf24263bc52b15,
  0x15aa2bfd0b28acd296a08bb206c51413c60640e26cd9ebe449d7e89aab010f252a260f3452960685bb4768eda2c44599d
          ]) (by decide +kernel))
          (br 162
           (chk 7 4 2 2 5 14 (p512 [
  0xe2cdd630aab2e4253acf245448cc77e9d771525623c549668a9a536f3adca14a46dc67a31d2727c63c2c95c55295f90b1d679b94ef8885351ba5bfcf142e42ed,
  0x73d798b753481aa68abfef21e32b454cd1e6e5a08a3bcc7f9e672d05d6888ad2ec55976cd31478aa2668d53cd663c5532b5243f6f240d76c744646a713e48ed,
  0x8abfd0b11b2559b032372b2da80b945354b7f8952
           ]) (by decide +kernel))
           (br 118
            (chk 9 3 2 2 4 19 (p512 [
  0x9929819fb4b7287f881d4d3ba5a16d357cb0c654b1b20619a554ad95a548da52e5103a58c29ca952953fb17ecf4a98a59ea9a2cf47325153c6065bd95859cb21,
  0x2acdbf45c5a157dfa8cc8eaa5642c646a5bf4163237e993074669a3f5291fa75171a3c5444dfa8ca9452d13a3b96db571fa788c90c9819de6bd04cf4453b8a83,
  0x58c8ca6ca606779d627755788a5a338507ed9d2a4ad9a5890b5f907a5d564e565193c47eced118ad8c729413fd2a322b0ca45de528cabea0c1c3c606a4bfc58b,
  0x4b369993152c2b39fb2981d2c5569620f418a94b94883d2d270ab3c53f032e252f0b49638b9206d330481c556649d15779031a6b74ecaaa072372dbc5f854eaa,
  0x4cd4e97e72941526ce39626504c960d5448d7227cb763a4e09dc5519a9a92c77f8e5898ff75927778eb34c69b1c83acde251cf12b291aa755167a99634d08d39,
  0x14122244
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 19 (p512 [
  0xc9e3037787fa8e671ab2329430f034855178dac296074114754cacc8d4b506074f7c879a467cdc5291215c55383a063f6527ca9caba4e8d893bce2a7cd05cb3d,
  0xa6d62ae66c54f1a08fd5445c9e2f322a5451553a82ffa79152be9522aa9103aaabe5ddad419589daa6a6bfc54d03b5878af2d579a9e3ae76a7908ab4651b0cd8,
  0x4d9388cb958a1669184abc60689bf59a3fc798fb033f4a3a764453b7ecac75a22cd17e23cc746b962a3fcb6a7715334f91f2e590a9c3352a8a862a3266a2a952,
  0x80a324447c87fcae9b231f27fa26bf0ff2849d81a5648c5bc1d016997f4f2276b7e9d6252aca46952064f96b95c1c52e8e91c4de24a5111fe88bf5411e66a9fb,
  0x60e79b9464b146a8bf49d4b566aa94bc57d2465d523246c72dcbf7eb34a3a765f9e234d63a9903be99b151033cd3b8a91b3e555455ca1de8199b155b54d3ed04,
  0x48460ac6a8abe29559656eaa68afd55755f863ac4bf17e40d629f2567993e9520e85acda6fd24614b6b5717ec8cc948
            ]) (by decide +kernel))
           )
          )
         )
         (br 160
          (br 118
           (chk 9 4 3 2 5 16 (p512 [
  0xac854a2dc8190956ca4b9465070b3649a681c6c94c85ca16660c0d130ff40e9ace983813c60b3d17e2128a9094a6ea4910e58a52adaa9034ed27455295ca4345,
  0xd9195345b52740e0b4b959611b4e54664618d81d54e594ae420678dd440cefba99b0906777c645d69a66c852a42434e128cc9c81a935719a24571bac6c66971b,
  0x41d1350d2b03162efab93b121b392755676952428492125556a5242e52331b119a597e8da4329a6ab4224bf8295a2b54d3be325569210b6bb1c3cd6ee524eef9,
  0x55c8aaac431a8cd27659c84ef17e90864c84c79d8ef66a543350ba9afea131b2b8c8c73ad294ac20a3294a435715f90ace48702abc9e934d28694a268c894b94,
  0x6aa4ad611555293a85b1c55507a9acc91bbd122c4588b142ac3155552b1912377a0eb08aba4e72926aaa4ada42d0324f2b23695ace0aa11032ccef4a6de3beae,
  0x855545297916285335612962a45
           ]) (by decide +kernel))
           (br 114
            (chk 7 4 2 2 3 13 (p512 [
  0x3798eb16e69c2521949f211b2370949d421f553296b0aaf474f9730382cf4958fa6988dcedd6bf1f28486aa7662d369617315465519e909a28c73ad454557f23,
  0xbc77c8463d9e16465e72b2128cca45ba428a8236a5ace0307829e63acf369cec6289d2dac55347d2167994e95909035369646e2ac91de5b8c92333b4ac29e330,
  0x40d4d242f314d82a430b14b51480c1e0a1
            ]) (by decide +kernel))
            (br 162
             (chk 7 2 1 1 3 14 (p512 [
  0x140e2a9924248cf36a9538a92118f1915346c560e4ae024650145606a710327d5a4e84b2cdd64ae0240e2a77c24404a715338e3280cac534958ca033b7f9e305,
  0x3fd291218c9aa8aa02ef0aaa4683a563290a028ac0c94a0640e3280cac669554052
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 20 (p512 [
  0x1b347c9feaaa56e39d86a9fcbb2a42eac25556e55d34a5cad7741cc0895933071ab0359a2af105baa75181854606b3adca1a7eae2a26bc0cbb2be9683be67b05,
  0x9a2cea1a06ffa6d2e5635d55172d322b134ac90aaa95921b68ab2c53a9515535ea65364295a869f256c6a02a9242a6be42970756edaf118e555014aca931a26a,
  0x3b18e48eae9d8ef93881a668e3e50379a549d9f279c859b15242466062ab034859a207554e8cd7882069d33543172f1aac9d6d0b65996e5c95b3e47fc1d1a3fd,
  0x5fe4f4ab7ca952a27b192ac8097723206f30997f880c8ddf990a7ba8ab5291a578ff2ad8a25cab1f4bf9ebe41ff0191a4e558c7c8cab50aa429ceb48df2719e7,
  0x12667a80aa440c18932d320654b2481aadfe35df321528f114b57a36f91565095e4f5f284bbc71992559f278a0f21071a8691bbc2ab4d91c0c69a3281aae83c8,
  0xfc4791aab284a5c8dde7914b3ae7a63c4c93aaa3bc78be4c1265079ec858a0a74fa3677cf4c718e809d69e87577967234ec8098a5bc6baae7af90699f47cc4cb,
  0x651a1b54d4ed3258879c0c27cb350be5219e8f91aca127d522a5232427d5c814eaf424c1264a12ae7af949c2ad091b67a4b942a68c191bbc54c8763cb39ea9a3,
  0xf20a4a15845dcf9578ff938c2bbe36ab0f90ad52aadfe77b36122e452e068d84b7524255cb781b347fb14295777f98a75c24798ff3ce4228f4981a9e333d0bf4,
  0x272965f9219d8c79193b7c9231f5d680c2441d033bdfe9d8a9a49074a8ff6690762881a26d53165218b751e4cd0d581aac56a0ebf24240cc5284f25395e60ca5,
  0x81ca4a592b8da424ad4f19237011437f9e7
             ]) (by decide +kernel))
            )
           )
          )
          (br 158
           (br 124
            (chk 7 3 2 1 5 13 (p512 [
  0x1bfd3b44d07a5c2433d233160635c63551819e272adc81a934f4c82936b53eae2ac4496e55dad4f48ea30341d4e314cf54c3156e9db8cd71c640cd736aae1305,
  0x45e222a90bfd0728e3acf357aeaa8bc4ab06b9e67ed8d435d62b23bca9cb1a9658d4bb597ea6957ac8e317640e8e57a76f152e422ec7d94d3c71895395d6578a,
  0x1132c657915a392145676a8bc49087eca4a9ab31509531723215
            ]) (by decide +kernel))
            (br 145
             (chk 7 3 2 2 4 12 (p512 [
  0x941d15a9895295630320e4a5ca8a8d8c6559546074f12e11aa9ca505818af20a89d4de220a52aaa7ed8519588f14a4cd29494b9433a865299ab3327113be8aed,
  0x6495b073fc7fc54eb1fe58cd33fde28a9e6434ff75cac829d749296414f15151
             ]) (by decide +kernel))
             (br 121
              (chk 7 3 1 1 3 12 (p512 [
  0xa14d83a2321af8e553472d1caf903559034bdac90bb51118a7f8ff76d2632a7083b54ed90a2a11b15484ed6490344488bb5a6992320c555c660640d154a5cb4f,
  0x93bc41e35f81c84fd1e31114d90a0e88c64788af206d35697264d1462ab288878c5511252e513e78c0c25ed669c86a
              ]) (by decide +kernel))
              (br 119
               (chk 6 4 2 1 5 12 (p512 [
  0x757ceb628cf72859d3f27514b70c55ba4f4b57e77092a6a1856abc978494539636ed312a48e3326a6237279d9ca54c3fea659a1b1b76a231914b889157fa06f1,
  0x4ee1b21095a1b0aa297
               ]) (by decide +kernel))
               (br 114
                (chk 6 3 2 2 5 12 (p512 [
  0x48dbb4a9a9e769823556e17660b3cb74f89f1775353c0c678a8d3c4faa6c92968dbb453bae0f3b11b829038c9d690d1c6b976609925fa77130cf75919819fb29,
  0x1f55354
                ]) (by decide +kernel))
                (br 84
                 (chk 7 4 2 1 3 11 (p512 [
  0xd082d464e579ae957887895b2141549a7a647e8fd5b93e1775316395a862ed2b28727b59cdfe6b84fa2a59977054a60633d773fc69c5626a720640dfe4f9a6eb,
  0x41466c84415157fc0c8a97e40d278284e95b0
                 ]) (by decide +kernel))
                 (chk 9 3 2 2 5 18 (p512 [
  0xb105599024ed2a555d62ccb9234829097ea54eb4f9fc416068d9d6c11622b4b134cc94aa442fcab4ab344a4eb69a9481860c15214f89f568d35292166d15db2b,
  0x3e49d4b57e0e67bfd030ad29cd38698aeb848aac85031631cd03839ae8abc4e316657821b275deaa41ebf637f9ae183054a606a72aa82893a0b637fa0709b58e,
  0x8dc1c839030321a4a50581acc32881a929f5699a52bac649473fd3e334a559c868aed24e7e878d4d27223437f9a66b859c44bf34dd6292acc16064ec60b8cd71,
  0xc148489733c50a548d8286092f0552a7e0640d853f55749d0920643503a590384c1482982415668ca9692425033341e33b56dd4c294d446be13ea9bfe32a5908,
  0x5335157f8d533e772178a642a894c25664444ee0e46e04ff8294d21293ab4839fe6d4a97d46c5599f3b155849e2a1ba84a59e7fa542de522ddfed31fe5b959a3,
  0x6a72120d593cee0e3559e15ac94152a1765596f4d8191522aa7c0da6254bf45434d1b41e972141453e9aa394f69c0d3e2264ed855dccf446d70d454b5a2a6689,
  0xc55311953f1229b193c68e20b4da9bfc5348399ef1306d7298189dbf49d9e282c35534845d9e30322a5dbfe264a42448181bfca3a229f2cc4f96650d7e69cedd,
  0x1c68dc1f222a703a1953bba7c83942435a68294d4f89f33d62bbd25fe12a22a9f33e7633e530d2cd0375c24829059da4218c2ee1b5327c57d0dfe28f49185a3b,
  0x69c1c34d1b1a6957fc848a86aaa6cf314ff2a2b182c0ca5869cee1a1030321a81a5481d0c2eca54095e4a8953255b530d3a9ddc8a86bc35034aac4a9a0ab590d,
  0x236
                 ]) (by decide +kernel))
                )
               )
              )
             )
            )
           )
           (br 148
            (chk 9 3 2 1 4 16 (p512 [
  0xaf5552ceb34e1b279d881bcc44ca9d2e06c9256bf728cd5b549284729430907b59bb483a1240dca54ab68a0b5bfceb8696672a9b2714978d14205fe72c0e32a7,
  0x52e0755769fac918e75afe8640d5f15a86a42ed53c7e8aaa970376a9f490ebb1aae79a06a5d0e56524a8992699d6a58c9b592176c356d1fe759db5503b57ea89,
  0x5599a898a2913c4c0caf3dacd42ed0bd99b551df4d939538dc647e8eb5f9e2334256aa42c34a510781966a12b5da3cd514869e14256bb435caf7f9e675c8c848,
  0xc4cbf296a4846aa74750cea1a48dbe91b1fcfd4ac77a0f539da555a161819fb4b44c7ea0ebf5c8b90ea42c345585597355296562eb4d8695e9508d4394591bbc,
  0xd72d568b090ca9596640d2783a261a69d11a48cc94eabcc1069a55925dd2eb30a5aae9d49c8daa89d42aae1a5dc8195f233c44699278c84698bbaa75529566b6,
  0x54b48cf11c6758a9c354231caf55854dde7fc34fd52d922c42cd54c90c6ad24ea15f85b97e919632fd9e18e5bbfd133e4ef5595564c34435de759fae59d81dea,
  0xf91cac95f
            ]) (by decide +kernel))
            (br 83
             (chk 9 3 2 2 4 18 (p512 [
  0x3a224352117ec7a99cd8311531d7e17f09454e74318e2bcc718d4ba98ed25d67072863999eeb34c57e42f39d8a4a86a6bfc5f92aeb3cc2ecc77f9e675cee4719,
  0xbc66a96c740dfe2074d759e640c81bfceb444f3a283634d8185fabcb0a9aa29cea63074b514a2d8e86ff28681bac296a6bfe871109f40e42f39594d2fc354b19,
  0xac8ff5b84a976122fddb0d212ad29ec5a2840952eb3fc3c4bf758c679a6e863b4ada496731c84c1cd335d132128a9a72b3e46a9f34922a8488ad36ceeb9dc8c2,
  0xa9b0631c4157e73a189f2964fd4c31d4b24f5339afc4f8b352ea6c98385db1c6797663b5e262c5a634d132c55f485e650c809014fb4dd73b1578a8a9aef092a2,
  0xe0e40d43455497c8a1a975358c69c1e2219f113fc679feed2fcd375911174909f2af94288a546aa2ab179cac8a99e18f4d1675d98ebf25680905455213b57e73,
  0x3758f140de745242515e2a484368e9933cc52d6a2d260a2422aaa5c869b0357c4869a4357e0f321424f139d4c54e1b437f90514ba98a5d4e0b452974722b0334,
  0x14929aa4d84819e74f14a628eb78ab419e8ac34c675afc3b5fea78ff414829ff21819512fcd
             ]) (by decide +kernel))
             (br 118
              (chk 9 5 3 3 4 18 (p512 [
  0x48b18a9dea116e79a1642cb141d6677ab6762fd4741c84b1c31e22a48c73bd633b918839d73b20e569472b6762b49d95d644ee0e85a465998e77c4446c557345,
  0x43559433ad661fc4cc14d341d6e204e531d7f0d1e251cf1908853957ead9590b204c933c469643fe16a9aacb71fe83ac4a9bbc828eab31e259a4e2fdca2dd078,
  0xc86936f086d254d7f9df271e6eb9d94f55ca3bad3b91d0c088d54e5859de8dd4ceb40e1a19f0d40c5fb94ef5690d3bceb3fe86485e61fe85c24f10854f8c73fd,
  0xea4fb1ceb5f96b564a4b2666966558d761f3e49d7e31cbf5bd8ca3949485565fd5c779fe3ff123fd634b9594d29a3bd5e42cf1638c75fd8c63a362de0a21a82,
  0x386a3653632525e30b0c0cae9a8dac4858af42ca58c90bac905a4d4c4aa224669aad90cec668f3207050eb8cb369a19355ac9053fe9621279c654b21af1a48af,
  0x30b384a46ef589274244464e7890744696296b7c2527a4c651b0c752e328885bc4482c64ab939fa41458cadbac66374d11918effa6a2289c5484a4f59a99490d,
  0x36434924e48d113cd618ca36156c70bfa6a0b273c4fd20b1b85852c65150a54ae336314946c8c42527122a395b192ab158690929aa4c9e569522a0cac73ad72b,
  0x79c9c93a96f157c5ca1a52e221e71546e334d079ac9fe52e332110b3ceaa75a9a10b7f8b7a9d
              ]) (by decide +kernel))
              (chk 9 4 2 2 4 18 (p512 [
  0x520a8aa9b112762748398e809d70da29671e464c85ca2760a4359a4162248e2b091de394938ff9da8672c342de0ac5908f30b15bc14f18a881c14bfa4dae5699,
  0xff42ca6909779d6c962c846288694b90a22809f2ff14fa9a1b071ca7cad6eba6c5427cbf7589f4056e2fe0e2750d63d16762b2a4c14f1394639c678a02405e71,
  0x97eb183cee8b09086c849544e223fd03828b5b1ceb5f8ad455e2455e610572c452140e8a1d6a594d33d7f092131153ca68b749ceb3bcc93c464c261a2d6ad982,
  0x90d2758e394bb16256add4b0c74aa96977e8978097f33ce51cac7315de4354d2b441576b7a9641592fd2170121aefb38b31ab677594d48d5919e91afc869fa75,
  0xd3f58e8d96e93955534bf48c27cab66a0b2710da6a4695addfe899217789f75cee862af0b3fd4b20a434fd63863a06ff38d6f2315a86d6415f4b40e47071154f,
  0x350d29aef3ae922930d3ace557d05ba882dd58a434f93ad4da8c867642d5348c9097657949b6c14fd18e90c3466c5420a5bd5519a9852f3e82d3482d4dff2710,
  0x3fd3f0d202d55f818f558394d779d70d589233bd4953501669632ecb0cae0b194443fe1a55415695869f2ff404e5107729627cbae9b150ef31e32a78ebac88cd,
  0x759d91193c5472a2aa89033c68620a415727295b6d9dc844eca6a94e582d244e8aaa42cd829fa3fcb13ad13107b19d6a5c8c80923678eb72afc534a9a4e95868,
  0x2c63e5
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
private theorem c0_sub_9 : ClosedState 218 (0x2000000000000000040000000011020000000000000000000000000, 0x88488800000e000000000000000000000000000) :=
  (br 137
   (chk 9 4 2 2 5 23 (p512 [
  0x655318b412df493f8fd5fc247983fbccd74791115701a797e9963c9c07d3ee96264fb8d946a97f92b192559ca4cacc20532eb292b3c2c85a9e42dfa82aa64ecf,
  0x2d7e424c3246759a6810c3424d73facd4f5b8619335f0e54ca3c23c7f95a1a25d864acd74cadc7aa16bf176fb5492b256bf2461faa13c5e669d3c7e8b74b9a65,
  0x31098a03413d58e86c5490ace43531638f5156a54c56e21a80b1e2a6ba6552ff13a2730b1c5ca5bc2cce561a475f3f92b54ceb3ec91909719a675a045edf6e54,
  0xd115da36b735ca5b0a1de623d4c535e470d10d91a62305233cd32c7908b70d3a0993712acfb35c458a14357620a7d4358e504ab5f9ae7dc8c6a93d59501a09f7,
  0xc80a0a29f053c64606a51c05552362a41515609153c49d9e36b505119888ad5d6f17e95ced110d52799a8adae1a99638f5464c924698afc699aa889936724655,
  0x7e931725b9267f17e7aaed1614652d2d3b2527aa174937852c04f330480a7353a78b6a845dafcd30f53169e6f9a8f5272b097f012636542e57412166696262aa,
  0xa1162669ab358a82c5427f91846c55821fa789ea8aac4b997e91d4c78a923fa34469a6c13ed3c11e962ee465f8bf1a65f9d4275fd77ae90b4a69228d432d8bb9,
  0x43ab9573b96e415ae3562a4c4871ddf655c8135cb72965d8d7324bb42d828aa8d3212b829a65fac46694b5314652b54519268d20a7a9aa3fa6c66a74a59a654c,
  0xa19
   ]) (by decide +kernel))
   (br 125
    (br 147
     (chk 9 3 2 2 4 21 (p512 [
  0xccffb1ab7618282754582952569fb0d808d7a79471d70d414753b4e5236828775dc8d0124675a36ad5f85fad70d53cd73fca6bbc535fe6aa1a5f90156a7e1335,
  0x16122c33d1192bb36763cd0b4ec993bc79a164250d9dd648cdac618cd28ede5da172321627e7621d0b91a955eb3296194ad35c8dbbc9d9fa61ad76752cff8682,
  0x4e9aa811829f252a68b4d855b53676ef84d9c858b3c8d6927a98a46d728685a46ff2d213e46af868ab3fca5a75de2957748cef1e2ff8daa41ee1aa3a3251de63,
  0x9dbbc7593b4f87711a56b049f5a4eb5f8776b856cef232dec315b40ced5e21ca59439189f52cbf9dc350b7285be4660ced6552ca5ca4948ae49977437792330c,
  0x9556c70d91a3219a5953539a396350d4d1ed47a59472c2a69ab4b798c1334608c1a0bfd4d8493d334a5a7b712fc4e99a568b25fa970d0736299a5fa962b69b09,
  0xbfd4b35ca8ad305a39693ac82b5eb21495fdee529184ce150913aeb56e762169da0442d3e3bb052357c34b1a9a949da869631416697f013b4cf88d356b63554,
  0x5ec8dd853d52c4ecdaa49868da0a91afc4ee3282a46af0fd26227aeb68e866
     ]) (by decide +kernel))
     (chk 8 4 2 2 5 14 (p512 [
  0x8d556be48289f48d4245a9644482b049148e1ad703997654ac54b7a8bf80bfc52858bd46295ac1d0ca5c65fe1dcb14654b6785499c3fa9652d5acf5fcd68f1b,
  0x8c3bca94e4a651aaca9a4654e42c31295293d50d4b62869d3d2352e4227e6a4d552ff6b85293b0506e3f905588d5274722b4569fcf143c341aa4fc357ea79128,
  0xca549f24ec799cac3c65232925553b869093b6522530ba1d9dde4d54f21aef0ad17e4bca61a444ef91922cf1835fa966b9df19a3ccc67aa613e69d4c519e25dc,
  0xb10d5dea642d11216a5087b3d55de2234f6b94f14fb3b5d771112cd9f471ff6f5d850c7786a429d825f2ec1c35df67222444bf77d1dd7232224251948e4250d,
  0x5bc41642889614c61ad30ef13e5f95dd66993534e323ad353bcf994d1c9096f50dfe5cd59287633ccd31ca69c668f
     ]) (by decide +kernel))
    )
    (br 153
     (chk 8 4 2 1 4 17 (p512 [
  0xeaf0b15a50be48cb3ea5a7b5f26a1e592335425f8cd85c2656ef2ce3c636568f52aa26a9dd5cd78da52a3c34b0c25de1768325c48561a4a62a2961a1d9e16cf,
  0x2a79c8e8e0a1a7c54454a99193e434a15bc6c56894a42ad3d6ae2b4a1a3a470b7c9614054932650d1966919285475784879a32cd4f4bf115a5cd4a69ae57857a,
  0x1b8694d0535694bd254137a8ca18a1a5d19b4a9acd129b4a2a18b15b08ed3d4ad17694afe863d494ab34991d9e16324f12323053190aeaace1c24d8ea6afc556,
  0xe7d62af0a4c8d2b57bcca596254884ac6569ed3c2fd6e4c55f9d89ac746ba9a3da62b0d4c5c5698ed7ca7d9e4627b55355534c4a9d7c9d8d52ea908d5669e6bf,
  0x2acd318e69dbc7c87c
     ]) (by decide +kernel))
     (br 133
      (chk 9 4 3 2 4 19 (p512 [
  0x2431cbbb7d0dda5bc7a9e682ef30e8e2d6ff415013c4a3b0c7196b4c9da84a02c79384c4c11b5237f9c6c720230d097189f679051fecd2b553271c676b4e56bf,
  0xc586cf2c64d8a3246586a6b6d8d875ed8e5754120229d8c58c49ac69f48d8f4346c5d8d33d9313bd0db3cedfe29a8dbd4e328719222ae95f0d28688911223195,
  0x90ab639527193b5ae1ab17f8c74c42cd31a0987011157f9e30d66c9c939573fc86c9d460ee54bfd6229642162acc9d43b589dbbd271df0184840531b0bf4a4b,
  0x549628893151b5ae624353134d1b4ad5a9990bfc6b9321dad738e6221b7f9584f95f2b43418701ada56d78284fbd50d38c7f2823d5622bb5ece0ed7a93286b1d,
  0x18c9093e512c70a9c64efa18ef4668e771012ae8681156aa8a1287098ca7c80aa457b8c24657926c1acec7b1cacb5c359a4652b25741434ed112a2cc4918ab32,
  0x23f43ea655226d6b868ef14377c54f91df291ea77c8c88a470db39153c4a9b06aec647aa33310ab7abe4b3cac5adeaa9156b5c35621da50abca31853e686424a,
  0x9a2964347a0839abd192f663a329dc842ad4a76a8c31cbb1daa1326876784bbc55aee91a762462ae875722b47a087ad0c7d2928cbbdda3d478a46ef1de80d0d3,
  0x1574955515245434c547471219da8e51e92ab957484cda1d9dda50c47602cd56471c849884ca94c92ae63bb6865854391d9d2b29223b4355d1551898a84f15b5,
  0x3e6de09d4c9db9f578ab465e6b1276989e67cc84b387726c8ea234316163c8d4615f234359a2b463b14bb222a59089dc64a1a8c59c84578b34c6424c51931d9a,
  0x15718e9f21a8da936f2467c88d98f493e5ea9596b86c1463a1a7c8ed3e51eb3882bd519
      ]) (by decide +kernel))
      (br 121
       (chk 8 5 2 2 4 15 (p512 [
  0x58a909109939aaef396333d098a332748d8e29719119938ff6bc247fc8c6bc56564252b7cac49ea6251cff918ed2ab113e431dde7aa8e3b5098cd7c9dd5e5721,
  0x2291c242a54240471aae4f1595b34528c5558a54b8e3504ff958ffa487692f231d666cae221564b9235654793bbd3b27649d47579d649d9b2b0af91a8eb8bfce,
  0x4963901202a4c24a4a02cfc7450d5752e129777911989099a88b14f2b7433b5df154c51109d2949763c26460a1a9b0993a46ef4c67649c719fe78c442acb393a,
  0x95b2a2ccd74648aa52ef93a230918e61a120fac72ce02405197a85247fbbe5c8ca634777884a8e8aa9eefac863957011f2aea6b43564406baacc450991a1c315,
  0xb8c9d85395351def91ea80cac4193a5092b458ff49e031914d3acc3939fe3f6023249d18f6b98c44
       ]) (by decide +kernel))
       (br 117
        (chk 9 4 2 2 6 16 (p512 [
  0xd1054a6beb319a599ca9a93a52c33d5f95c15358694b476329f6193d27b1550d230b32b51d4e5de5b8ffb08a5bbd052dd3210d862b4c33957f0131ae3a09db27,
  0x351d5b8ef10f0d4757e3bce52cebb29646434a34acb1565052fe2a13eff20a56afc7fa0ab70875fafe7717e828ee2ddca2fe6a59c06d61015b972518b73b9cb0,
  0x4061276a046aa7a9490d4149e78a72777f94320295d1c88d7c6abfc2968e7fc5450e8e8a8f952a64a1a368ed05df23202276ef3fe1a58a3a1630d828afa027fc,
  0x9d849335710d84932a08afd7541959578dbbd6e1de8690d4cbfd6b3b68e4bcec30e02829da0ab9aa8ad56bb0d17fabaee405324a61250d3d4c52ba0be44a61a,
  0xd32222828e3a1ade1227ddaa0bfc335f2078d26e6c1ab7570bf80d7dde71957485da6790161c6c71a6a8da323fd5d425de76845c34424992761a595835364367,
  0x131334aba2a62c254723aa3d042ab1153521a38bf5ba3220277a9a90d1c80ad
        ]) (by decide +kernel))
        (br 113
         (chk 8 3 2 1 4 14 (p512 [
  0x795bfc54923445de19a9ebbcc6bfe82868c11925f99a774f515050976cd2fc8acf5fe11ecd24cbf9d8a694a64bfc505fe9daad5aef31e1257d232569aaa58727,
  0xa921a09213e4ef21a90ade123787ca1a9dd9c4ed4153ecebb21a908b754a7207698a82a7a1c869f5764041550e8b57d5c86b264245bc357787919412428c95eb,
  0x80a827ca2c8aa22455160b79da4701a0c6c80a366394f48d163351ba0cac9d91954eae1f2b755ebf092228
         ]) (by decide +kernel))
         (br 127
          (br 144
           (chk 7 4 2 1 3 12 (p512 [
  0x13e523535ae1ab11aa85d98f1186cac33cc5848d75ae568d8a6a95db19165aba565952b52cf557632918badbd8d4f462d96365c55714b6f3c47aaec52c65db31,
  0x1af2333cf93b50944491a922dec294b609f34f8dad6f530a576ce555455255191c347aa9a91ace46ca7a22c
           ]) (by decide +kernel))
           (br 149
            (chk 8 4 2 2 4 17 (p512 [
  0xd5ac29662ed8c863b07433f6122630d3b50991ac41db478ca0258c80a7b0950499b483ea8a6294b0115aaa94776c669a156b77c96b86909434868ae5dade46cd,
  0x76a27e89ac65dabf24e88886d8c5ba8eaf49c649aea394b57a2ebaa09013f5312fe363bdda404cf434f984cf4a19da988736b8c7544558ab98d74f9868f52cb5,
  0x7b506027a947595431ea769829318e29603114253e19e91d761a29e8dc050d24652a8e9914b4154c144fa1a28486a65412baa0a13656a8fa3bcb597684c355a5,
  0xa1444465da86a7c4191b445e253d41508936ba1a91ae491992c1119435111bd8e848c76baac4c8c5a0a12af21a4650db28d73bcc97698333d56b70e6918628fa,
  0x8d32476a4684a1a
            ]) (by decide +kernel))
            (br 145
             (chk 8 4 2 2 4 16 (p512 [
  0xd84be452a826a8ab76901638ef405f22ec8b3561b311f26ba021fcab202c755cd7a78d71ea2c5ae3d5574f272156a577cf62a176a791b01828c735c8b4a61aa9,
  0x866bd054f16e8b8a905544a5d0cd55252986cf4808cd58cbb1faa5ab69e19a7ad05294f4809af432ba4a6869cd562a52d3b1712aeab438684cb3450a92a1956a,
  0x45c4866d5d61454c5a9894ab5624a5fa1174b3353a2c4bf6a8b3d2caacecb39175154c9496f4a676a9a97570b155982304abaad0ebb0d2e2a98a56b8f162862a,
  0x628ab2bd9a7f60c5199a5fa0abb1e2b78b7d04beadebb9ab4fa5850c05293b59a4057e294cd5a48dbd49c91b49d9ec1d0ca795da1a9a9cd562aef28aa5a86335,
  0x18714b
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 18 (p512 [
  0xc58267cee1b352125747a9ab0d504559a634e0250d3c55a1a80d0c156f533553ab9aa86cf62a55d294c4a4a2b012027a8fab1931a994b405a6304aba1d3e36f9,
  0x24335da509558498ac7161a7a7ca5acaa9975b096263c6e32a49099385f8a9d353e455533b808ab2969ca7cc71e34120219b093b63231d018a8ef8dcee862e25,
  0x319dc344c90513a66d4cb1c9e0234cbf415ea444a98fe31d32458ab49852c545fb36831b1e27aa233b779154a488a8aa993145498aa288dae769986aa419eed4,
  0x1313068e306de67dac2b8f6b78c1a9c268618b092a284a6494a12b5e4c9489122ca1286c7849014cc54408ad356124245fa2cab1ea6aa06bacf222314d5446bb,
  0x9205da455011aa6d52682998d884c64c153d311ea0eaed8ca2284afc64a32464f25c55d2328dda58567971576633d23253ca7c6509a6b3676ef182454cf2e353,
  0x4c7f4994d54d3e7d1614c5398c9923267a1735949fa5c6539a685994bb4b8a9252851ac6bb0f25b90f6fa59155f949668ad5c5499ed04a1926335156469aaf99,
  0x23098cc9c3aa8a6ba0a103194469e4ca828488299b974c44e29ea9a86f553509446bb3b1314047daeb32888ab15cb8956933061250cb1a869352419f532fd461,
  0x14333228543809ae2fd057ad3cc2ae341297312522657645862dea8c96298a96a59c99a5a531a0d2459e868da0a46c2ad8a82a6450c260211566a974346cb7b
             ]) (by decide +kernel))
            )
           )
          )
          (chk 8 5 2 2 5 21 (p512 [
  0xaafc435192b97ecd09752c599ed416697e9f1da5289f1e4ab3258b3d9d911142a595e9ea235317e334bf9da83611924f8bb31cbf484f949b07431435dd165709,
  0xc7295275c8639474b15299559313145b8bf4cd4d492965f8fb278d8ad16ecd28e3b230cd8ecac50a9a46b0662923669315f9453163b3b80d04ed1da8895633c9,
  0x4305324d578dcec9a83ea85196697f2b8095f11a8ec8c5fcac5197e294c5988979ca6452d1b919929e9f6234f2869e83e87d7c866c76bf1b51c4b97e25caf2dc,
  0x4c79daaf0d4d45fa231d938c718b35475312c2aac35113e62a990a9c6d2b7aa7a0f9a9a4d5f0f9a4a621ed15a694b26aa6aef15b0c8c5854b1571b22e469aa3b,
  0x10e6796f4b17e80b1c88a3a535438ad1c88d7cb09eb2b063a7743444a5ac6b0d561a52a3a1cb119584f543564f5394d5444a4d564618980d8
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
private theorem c0_sub_10 : ClosedState 218 (0x2000000000000000000000000011020000000000000000000000000, 0x8c488800000e000000000000000000000000000) :=
  (br 149
   (br 95
    (br 133
     (chk 7 3 2 2 4 13 (p512 [
  0x3abd05618a4d550584882d854d09f769e2909ff071fb01163305fb31a0c9c4fa0244c668b176ebc1bc2f95a9378b4c61abd018389318257d1c57d3dde49d9f33,
  0x29fa484af30c76987774560e5da9e242b0a4684a8671b1ecf63242242b3d8e8257b4ca2a8e7faba71a020c7675a74d0ff0728f137689944cfd404eda78cf292a,
  0x51ce344ca
     ]) (by decide +kernel))
     (br 145
      (chk 7 3 2 2 4 11 (p512 [
  0x3bf6c66751953d0590bfc639f25495e1a74b2a4afa0866cc5da61857b54ff4343d95ea5b344da16120fb3d4c4b396757bfe43070b1c1d433e4eb446424062aef,
  0x28a90c1444d8e5b8a5a9cb728745535d60ee67c254d0ee6
      ]) (by decide +kernel))
      (br 131
       (chk 9 4 2 2 5 18 (p512 [
  0x72be8e21b6b51d6e22d9e555491163995533d1c89d04c77683b4f186d345cd64789da8297786cf444e9731888d30afa3aa64359f550d53b587411a6aaade5333,
  0x1cd55141fa3cd7d475bc6dca5143984727cd329c7f93a528dd8c8da52c9849450adaaa7ad51675cc142b56ee590d04484669fa64aa47ead6952ee9f61889a4c6,
  0xd7d54c92ae4ac155ec32c62144c5e2d54763622609c9523ab17e9e2d5596962e4a1829314a42a54b7e9d651cefaac768a1cc7f0fe499de64c75139394544dda3,
  0xc9e8aed0953362a98a92a3aa259d47909532af5b1e347a28a4de50d5144f60a94bc439b2494993318d9452aa4f6beb5c7511938d510d7c9d68888ed5ceb4473e,
  0x21a56c834f93d7f95f13186bfc1930d49932409e2cf0a13fadc41a7e4e29d61212ff029526a69f638b72b641ae69f116e52767fb1ca5a0a414524c49da3b79b9,
  0x38fe69c9c639a63f63b451fe4f531939ca699f3212c6afb5a9c1ff2746ec64a62649c7f9f275929456e6c1d55139d8aa98f1d3fe924548ed2e8a27b5f445a709,
  0xa99a82a1a3fd8f212bc898a2a968aadda6292a2bfd3b638f10e68993eeb3fc86b1e420c7535793d12639bfca9c751133c7f9d73b939494f54755c58d5339a263,
  0x1fec6bd9a7270d36
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 20 (p512 [
  0xd28a0e6eb72a9666adc66b1ca58836798327456124845897693a864662b097696b236cf31d272a65b8d5989479ac04f1999295853d29eff465313c4a5c0622ef,
  0xb749d3dfe698fd304eb0af3b9526391d5bd7dc71b23646dfe7c824e32c72328d98f0114b80c54398738dadd1606ac6d1550c0466bfd3227aff3e93d15633b94c,
  0x60c9c8289959eba2aae3888e3b5c855eff21a6183fd7d4716e730c33fd064e11e50d1c3068e5bc65272a6534f949a2698c042b50149a870920a262609fa82b1c,
  0x61a58c4cc358f4d03ad4d33e8f0d4f52a27ac998282c34cd46860c355a6ac46422ba50e12eb2a2fd182c729684c44848f13aca5d7d4ea3c647e8539ee9a2b48d,
  0x58e2ec5b97663c242554578c6652131306bb4b152a9ad6b98ad335054cc9c6abc493c262214e28ea7bf58f4b89839c9cc70cd53d478c8fab394724ea8a7a98a6,
  0xa212eb0da759072728e93bc46094e98856c2453c9dd620d7629e8f0d26224e49ce6a775a5632535432c7451da60c9c4658250e622bb517ec348c90d1f58241c2,
  0x5dc7498d254e15a72adc832a661a7e6621aad4cc05d72731c4f8a88f26093175a64fd2a21c72750c934c87ead673afa9ca894329b5193bb43267a49d439ac261,
  0x889fc7e8d354a82849024a9e251d3b33cc314e4191e29d8230460c653e11950b956e2a587052a27290d204
       ]) (by decide +kernel))
      )
     )
    )
    (br 119
     (br 145
      (chk 7 3 1 1 5 13 (p512 [
  0xa33521a7a7215f075dd4f404a3a7290c669623a9ec1c5ba9690d3c50dfec62034775d0464947324ee1fd562acb91073fc9b469574b055a433135f0a3ed8d8eed,
  0x1d3651cff095559529b1628b639d62c303404ff5b90142cff57a6448460a6c609f48baea8a22b6119f431ca5bc4696404d722ab716e63d8511b1d3cb0a423968,
  0xcd0aa9429b819015790163d1c16ebfd1ccf81a023951d888e39cd7c5
      ]) (by decide +kernel))
      (chk 9 3 2 2 6 17 (p512 [
  0x68c96bc8429b036a926938e390a563229aa53ac84a4e51ddaa11da63a8e8f14785cc447a62b766929143536428e957033e457a9f0b1fe2bdf24f63685c1de341,
  0x1e3a5a4c10ad2de12809f31b42c84a7685a06425c646cd77cc84a6a0658a631d5595d51d4f2c7092ba76a6a7a8eda68a16a8f31ea9ac0d0958d2d0b16214ab75,
  0x75c6475c5464c1c67be47999301999292aaed2427692a72cf46292a6bcd476a6aaba4f1984d2c5792a6093d0ad4ac25018da16292ed15e4ab9642514c52250b4,
  0x96e64c851581915808c7464b7326223c5114553250c253777fc6d2723646d532c4f3236938ef0b1945507445da232ff13935e33351765b99278a4f11a78c919e,
  0xc5b57e6613e5ba2a8b42c85bb509133455168590b76a12472167f9da16285b1cedc1a843b50950875bfc9f589095796e8f09f20e16af96f318cb347985b9446b,
  0x59da6a88a3a314e5908849da72c851daf8a3c0d151ea8ea2a58caf93911456ba9919f3378cf47f8a3c0c5692a98c84f94c88ec0d0b24298a6a99a784f9278731,
  0x5a892da951eb154c8e353d31514a2b94952ae7694384a2283a36989657fd7cf16486abfc4559da3ccd091fe8d9921e6a3bfe62ed0c749f32a7a133b8cc840fe9,
  0x630f5d31cb70d7afccd0b1feed1da8ac2632b108b29f9b4195642c7fa8f4f28e85d74a38ff51e9e3fd0bae9bcabc3ae611d45d744fccebe2c47fa0ef51eb311,
  0x12957c4ce169a9612662a88bc45795d53e529da729a9f24a4a19ab1522b45147c3abf3346f
      ]) (by decide +kernel))
     )
     (br 145
      (br 103
       (chk 7 3 1 1 5 17 (p512 [
  0x63addaa7a1210254936bb6b88b1636720b091eb4f5b8eb57c86a12af53d4eff1921623c8ed46942c3458fe4196e474c3538aba97210bf83f6378b0cabc255f07,
  0x1e30314e1ea7294b5d515115869e768b12acb32424a9627735ca7618bb2dcc329c82c05d6456260c381b5ceb1d6a7a583c6ba809870d57d1c57a0
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 18 (p512 [
  0x598f0921a7890d9092142e824045bd2cc784a6480a3241519c987aa5480aa69661ec6484fd6355d42490a0a509be1a57c29c34f34058e2134b26d7f83a9d5eff,
  0x3fbbace8099c788c5469629c9e67f0f3c396352eeebf9bc57509829091f2869e4b150addd642d192434b3ac20c895b9194058e2aa50b5707a0a2c5b976514b7a,
  0x33841de250e15010ce471fca64650d1763d8a650b1c8ca1b0345a9c4e6427c939415094660642484c65034058eb7b19972c245afe2348b3c49b3cece1f052a84,
  0x4284ab789fb770d7ae9575f9cb1c1e5763794f5dc319f44eaa466aed073f8789ec48aac03a761face59cde404fe59cee43638afc853d2ec630c63f8ef8321367,
  0x14c945848f552e82b70f3535297aa32a89678690d17686917879ea9e06132632ac78a0651503a7953af881d750920678d9d4fb09097e94148509294c1838a140,
  0x6c658741551356574ab86a0a89bf498a9eafc843ea86c120244ea260ce58e424848aea6509b3909a5a9e82a6c436a284850c350520d194d99742d56c7232828b,
  0xcec33784a5450befe85d8c63d47abb0cab96310cde1fa8ea7424a3b0eb18a758d0b34f1f5352c84b1d5f071f21170d5387ea130d3e56e0b0c4de2a7484d75487,
  0x78ac35d1629a9cb5142e065854352481cd6122aaa595794bcd0b22284a0a819f3611f2f18ad3c5b8963cd8e4753b849037683d2ccc71625294eed40c90a77090,
  0x2060ad775731cf316e3cd03589f226d61619fc85abd151f27983d4bb
       ]) (by decide +kernel))
      )
      (br 140
       (br 103
        (chk 8 4 2 2 4 17 (p512 [
  0x7272a742449d07532969389d9ca36937f850ebeeb9dc847f84491a5f1d49994e6ba4e9114e3d9862cd1e9d272f51eaff81947213033fd762730575c4c559ff0b,
  0x9eff08ba3accf23fd4728e8b20629d4f7fa852b4b1e212cc355d4ba38672dca1a9d0d237097f881a9d097583ad4e61a367fc150993ac4183473ad5346cd7828b,
  0x279cd7c14ecfb94bba3a1261a2a20dd7570a52ac8328af5172ff81d3c4e6be55a124d5495168e8dccc4e8da819ae8da9e51dfe07a9d3050116e2dc0d1b53c424,
  0x15d35c41903539da8da12ff1d620d76304af5388340d8684c9c2ca84d75fe29e4e25475a07
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 18 (p512 [
  0x56937fd3d272267fb0a172a0aa6ff3ce9b5f21651d0b3ff0a3fd0b4990b3ce863ccff9da7ca795f66c937f94da98ff42ca9b4cc94f8cdbfc9f8da9485abe42d7,
  0x432867944e970320a31dda89947a0c6c8da273913b097f8a78b731d1e454f53c53f0309f40e9e57c2c81c4c8da12424a78184ec14ed4fa1aff5889db05312161,
  0xc7143ae961869059ab0455982ad942184bb40d4e29cbb5bd3e12ff0f54a606294c32be93a9ef503a9825cb4e9e57c2e0a206e52ae6f898f544c50ca6d960a535,
  0x4a5cc58f1b26245a264c4c590ade9e27ca52bd0d2a640d0daf8bb38d4a93adc33682af8a5938eb4ed35798a126ac1a0a2bf524da9686a72c24151b3cd432854a,
  0x9b190533493a551e14eeb31e8624f212caaaac663397684599d4529651e876542c6a9454e69a4a662f11822d6a7628c740e632108f44d167694b20a6aa84c131,
  0x82c58689d82aae4e29a98b1ca3a7cb1963274596c78d3c69a5954779c9c594a5a6a964ed4786c84a393160453639e224e630da78a4d3e90c6c938eb49c75a4e5,
  0x112be0a7aa4240d4315f053d5212ddcccaa0a7a9492beba31c9f304af526834b18a5796350e970d13aae99a4ecf5334e34a95d58ce386d7c3c92a47962668909,
  0x9ca837718aa082ba9365b8942182c53374950e8f03163bb83d69689a38c72bcb14a55f51eba3d563b5bc498a9aa094db59394357f5aebf215385522481a7c335,
  0x5893e296963d4a3c858e2ec935dceb5b85751a56c0d21236af28e11b1b50a429db1ca28a14c58e31d6e52d454c4b7818937595b51e428ba086295e236ba414cd,
  0x16e999cb0533498a9a506028aa124452a588c72be42f315e90b8c7997f2923699ab730ced47c4c8985b324edaf879d2c282a6c14f264d7d7f4fbac
        ]) (by decide +kernel))
       )
       (br 127
        (br 85
         (chk 8 3 2 2 5 15 (p512 [
  0x14c88692b2731d0584abc4f9ae4058a66898a0b13404de52c33b5cc73d456a62b12069f7686bd052957d278494720a3b6cb1358c769472de0a9310549d0e9f1b,
  0xc642c7135405398884acc44aa0a52d3311649e23c61633682414f329a539930d282e390c9ca0a0a869214158ea593d183414164f092161930d42c3ceab21242f,
  0xda1952990a251d674782cd56428593f41077252ed57cf67c94b57c71c8682b722282a02304331bc990fd5393278d2e2629e1a58c8694aa49134d13231682c14,
  0x3c428ec182abe789dc7898a28913524c5908f1888c186a9c1fd4e20b
         ]) (by decide +kernel))
         (chk 9 5 2 2 7 19 (p512 [
  0x1a9e083aea82eba3b8e0a27649d4e5db14ed15da3867aa4511f493cee9a83c34898aed2e1aaacc44a895629638690d424f33b64e27d4b3d18a2a61a44abd9321,
  0xeb4ecb7869673d682a7ae42de0e18367334af1ea83a9e8e534f59da92c529a9c81cd8e81d053b3784e696c740ebe40d4b46e9e3054d18e9323753a3b5c58d034,
  0x293b4a0c2ec61af3d3b4f58d8aa98a1bd4e4cc1d5e3b48d5b4ae9f45753a3ed54514ee5b9532ed032bd4e29ab5cec419794fd1d32305db0d07d3b56d7ab3b490,
  0x9faa2a0b096488295fa9c4d032ca18e6f52e027aa4e9f1b0ed3d6961ea6bc0d7b3ac629ea6a9e70e534cf07383c9c53bad3a535111ea29e0e40e4f3d1ea6399b,
  0xf4326a4a8fac518a4c94b1bd7ba3b5e82304cf84851d4d2ee7b0513f352b41fcbb2c4996b979314d740d3e3f66a57d05e21769f44cc12b495095769fb410959e,
  0x662f163c4c80a1a41c9f9e893ab50d28ac14a8819d6a5cf52782c24639ae2551a05fa58de81a7cb71821e46f80a3ca48a693a931ce0281907899134067aa128,
  0x8ef978a0a8693d504a0a346f13b490c1b0a225bd2c3f662f1037c389e3b4fda8b2432505b087eb26a2a127a6798250531789053f5933981941295033049ca965,
  0xc353d4e52ac90f2ad99e31d6b83bc54e21a9528e4055d9a86338e069e9019cc142be0af14c840e73050b6f152e9f11252588b92b4b160ccd3b60e2a50364c2c2,
  0x13f4809fb3d2baaf95d94a5449c2dcafa2d75d7050cf4d4d72354d818834067229481c1539254eb649877888693950d1b273f50321a4e4fd40e0a296afa6294,
  0xb749d
         ]) (by decide +kernel))
        )
        (br 103
         (chk 9 4 2 2 5 16 (p512 [
  0x6a671b103418de4ed664c9fc2c60fa0c419bd8653a96af8381db0c7f29aa294d7a94f30c7ad44fe21ac357c9e1646ca714e9089d30d330dd724cca758c9dd6f1,
  0xd45668e5ae7a2e49530ddb73055ad632c34f53f95158cf651d054f4ed47d7c58eee7aa9eb5a0e4e09e58d2c4f4c32e6227c95f4465303105af89d12a4e922b37,
  0xfa4e5996e7f838af2023ea127ac9cabc1c7aa0e7ccce17052a252ca7865869fcf50c33fd5c558769870d3d4833f8832eeae772aea72a267a384f2d24123a82b,
  0x9fc76a1240547afa6651c3aec35f4ce7a4ce7327266ae9399394f4f89895484f527a116b99ca1a93bb4a5a4ea708aa6c869da1f45a4e15ed5274b93b545a5ccc,
  0x32dd56afa66ed15653a72f50ed3d4b786a0e4e297615151ba791b26676adca7404888b7234a1af8b1418c3538e529e03277594b2ec53a66222a746dd667222a4,
  0xd71296b96793a552109f29d2a21a8aa4eed296599e4fe57a43071eb0b3ac1dc539670753c86c9e062032775c4c86a360a786a367ca2dae258a74cc6194ed714
         ]) (by decide +kernel))
         (br 131
          (chk 9 5 2 2 4 18 (p512 [
  0x18731dc9ca8e63d4739a0ccdb0e6f8586f61c86c322a628b14152161a9c5664e30e75d149d49e42a38c38dd05e24cca0906638a722d4128263a38f64fbce96af,
  0x834e9338da1a53c1494a0a79c85925652961461c6c42d6651533509331f32146da664aa490909b09928d84f9870b29f1f270b7a69fa42cf36999339a08631bc4,
  0x929f06f1eb59618fea394e294c35ac5fcde54cc74f97f2c586839986bbccb700e2dc639bd060ec074dccc2ca9c35de6a9888a3a5be3eab0969893a2b5526634c,
  0xbb4858c33acc741b3ea5cce0a2cca713a4294aeb0cc7a9da2b481758f18190a434a74e94741636950fe4550575c8444452a62eb278b329c5ba0a6094f7f3f9e5,
  0xf906b7216a593d04182b324c93a723327449d2dd61bd8ea718fb9abe57c506bea39bc338d95f1bd8e51ca9b1d062c421ac675a0ca0a7a339389320d2743547a5,
  0x316219a22a73c87ed04ed316962ae27b2aeb0163c87920ea69342c58e3663a8a2031b31d0a4848dd156954890d34fd9c87ea4c831d74754e962b261a9619a4c3,
  0xf5110a17598e8b46c6640cc72c6335162c53afd01f13dd613d178f4193d16142d422cc555f1eb2113d76b1e4eae6a09ea242c746c7f37866b90ce505d63fa36b,
  0xf14246aa52598b7424f38ea2686b4d4e2cc8b26c3fa863634c5723af33c49c9e33b639bc504cebfabe66caac355f4e4a3a768aa36952163cd168d8c721378eb4,
  0x325035b9613c4a8d05a76b1fa72a7a79890a76b764c2478859b256e639613c41cea6b5896b769a76a728e649e62d684a4da661c414d3868d3949fd6e43486a42,
  0x1e2f349c7b4ecaab1c3c906475211e5136989318e9909e8b82adc3c58e79992283055bbb4
          ]) (by decide +kernel))
          (chk 9 4 2 1 4 17 (p512 [
  0x14aca3a90a5341a78bdd0533a3abe160f11e3413d44d9874f4fd1e36314c91f2b72c21bd56d30fd49aec34cbbabccc9897630d821cab321a54566f13fc9e26d7,
  0x9ca0c0c82a8234d5727941b3c9c415a620ab98aa224254166e5224e19ece4760a27e4293a989cac27724c671bcb928247ca5574f0fda08f53e4b1484c910969c,
  0x18a2e4b78294358c74829ea7cd664213e3f87f61921a0d1cbb4ce4f5f26631d36598c73f561c1ad60c98aa229522a78ac5e62431d4152744488d85874f819215,
  0x5e34f7c92759d333253d88a3a4a51544469860d06c32784857a4f11426423c4414d3319112558648683470b32c5e25b9863244f986b38689f475514ce2279943,
  0x2829a617858f530e36af21a132799da5f29cb63cc5b20a4151369905a5d7d1e0cc0b3afafe79126d34ee0b0d4fbac57a9e2bc8b52d3d0b92be9ed34a9331ea55,
  0x69634f1ea9f798669c75f53e363b476b4c5da06c98995f3d4890a7265ea72acc2ee36a2a960ab714134d1133602425c61fb157887e9e2e3132f52b229ee37899,
  0x8866c053e3cc4fb4ce31e66993ef115705a3aa74f0d384a22788f14344368e79d6455d9c789a72181871b4e362960b5f1da3d48f69992424484fe38d935f34c6,
  0xb92a47759e1679b4c4b1ec3ce8e8320a78886c2cf3405a612681b4cf327849b4c83b3a7cd39117
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 153
    (br 119
     (br 142
      (chk 8 4 3 2 4 15 (p512 [
  0x52b64e6cf819185b92eeb3cc51b3d311ae9cc8c589da84aaf278c8afaae8b39449e47014268221b1b59d0905d9da47275f878afc4254d9dc9c6b2029ac8d933d,
  0x1a98a32b76694d16f193d4869e75529b815894f14f42d8e5568e93d357e19f555051b4e547232761aacf3564fa76067ca2a8d9395348d121335154b8b749e9b5,
  0x1546de212e8b28f0b3951b2370198d04988bad5d5b53e361e30d46501938c55543596b93a3685d0cafaab3190b2457d6351d1b8690b98830a3286abc80a1aa92,
  0x8199f93c644c68eb5ace53d435ade28c867c350151cabc64f193afc67867a2c7d4e93e29eb1336335f098a6b5786a166bc6c9396e858a3c2e862c52756e3242d,
  0x20c568ad4b99d270854192e9a88124cfa9d0b5907472df0e8b19a7994f33d39aba8e2ea989d7872ae97
      ]) (by decide +kernel))
      (br 145
       (br 91
        (chk 8 5 3 3 4 16 (p512 [
  0x2c0cacc0483b35159c9ec515aac084851657b54c5bf8b1c5507206aecf6ce46466ac29cc0d07a3d0429f150f2f19e94215aeb41e1a436362a462a1a972868af9,
  0x1ac440e7a86866c650da3a9f1527a325e24853131dca28ab7c1c2ab555386a2a20f31464a6c54c8abb3d8092159c378fa9b20ea9a1e0620c458cead5893d18a7,
  0xaa2035598a8a5921a51555d6ca55d1ca395478692181a0399236869e29113980a325161a40519ccd4c465aa9e85f8f250a366f3c4d7869e61ab0d4f4a51e3458,
  0x10da48909be
        ]) (by decide +kernel))
        (br 95
         (chk 8 5 3 3 5 16 (p512 [
  0x9588419cab1c359f271ea22caf31ca31be1a434f5859314a50166865505da5bcb7a8c29abe0e4c529a688c8cd80d54858df0d232a133c2c4d586a9e85d362b47,
  0xe4c125229afe3b4ad41a1d2e1bc83097246a6b8dbe8a13c912fe6f51c1c772de58d5f1ca7b3128786a2a5be1628466a1c9980b1c52e0e7da1a43507568e35095,
  0xbf0b216cf57c25caf86a8228616872525251610c675bca09436110eafaa8af20c4852957dfe9a033bcdbccd0cf4595ea99e9291
         ]) (by decide +kernel))
         (br 81
          (chk 7 3 2 2 4 14 (p512 [
  0xa60e80d3c5308d33a0319638c757d47464fb3b8a68752b6b2c12ce0f99d2e6f129488f54d50d1aa86a2d623542763286e0d5a1628d9ab0d42e2a3c4e545552cf,
  0x1e36f91424b9196390778a37411ea51e029e880a2c48a0259b09479ca37150ee72a7257a366093965d4d59d8e434c71dd721dcc74e8c12e5030b08113f168d84,
  0x30a4460886a065293c9103ac4789624e98e8d1830be0e4
          ]) (by decide +kernel))
          (chk 9 4 2 2 6 19 (p512 [
  0x55e4da1a2f36749e2a8d15af15c898d8422e1a4e663071f6456b2af588a52b454d4a295364ea5d1b172af6b8d721b012b4569812e4ad789929b112acabd533d,
  0x2852e1a79a34fb49c2760e8aa368910e8aa37595791546ca0cc48388dc84faad2bd36455194347aaba6790279b54568ad79d043da2a67d4c354f7391015293a4,
  0xf5a78e35864e334529e43e69e8b10e991271bd6f5654fa5ae446aa6024050d1ea8090d508f34e632af15e4356753d0146919435429ba3c548c8e32428cb05155,
  0x6027b1aa4355aa3a038320285d0494a42f35790322d1b27425ab445a5c3d9e6af21a50b1d36142378aa9ec6f58ec28dc354d40552cd29625c4699b031ae5352e,
  0x6950cf2be0e2a5aeb1296554d75897287163839aa8d95f3bc847c8a5a0654d84ca48d1e1a2b437886d1cad43d2e029b0fb4a486ac51621a8704a155396aab243,
  0x9163191957a9daa3c843d95a6394222cd53b5622c552830925090e0610751eb2f54642c892beacf210b3bd6066a95eb185825efaa2abaf54d5f22e48386b9be9,
  0x1d064c9421aa76a94a90ed3554a549ec834b96f14b552534d0911ed630d28301106af45b1c588ed1dab18ca9a0fa98bd5193b65239425d19bea9b55908b11632,
  0x7ca6b594652a574ed1ea4668a3d69b070d72e50e35cdf0da5816d5f30652ad20e86a16af1ea0dd8721aaf3da82a9135575eaa6a941babeed90a5c86a162a5014,
  0x2f254d56430714b2a8eb29655439af0d0f6184a9132a1839f6f90aa434f2acc04436df1b24220c58d1d0e34661264f70b25298a6a1da86c2c86c1cf34e44c5ea,
  0x35c3b6962aa62992f53b652
          ]) (by decide +kernel))
         )
        )
       )
       (br 163
        (chk 8 3 2 2 4 14 (p512 [
  0x3c3929585193c4aaa7678c85015657e2d698ac29f1d68aac298c06972717e5694b938cf4c460e4467b0e93d2c869da60a62b1126cd296f334298ce63233616fb,
  0xab0d4d42fe2b5d262ed908c3c0caac848ae44c1a0690cc59a35494e8c9b1dab79e64341cc873b4765bd555e8194707a5c643c6428a8c9434cd56486a6a465e68,
  0x5550616bf116578c3d8c3c85cdd6aa50d073368221d5ebf859e681c5467992a09428a8f121a90a82788b77589b5195ebf83ca44a4af838bf0c1afc0f062fc9da,
  0x41d0b2629dc34f51eb35131769e22ab0b4ee1a435c6c91
        ]) (by decide +kernel))
        (br 147
         (chk 7 3 2 2 4 13 (p512 [
  0x7499495344ebc4c9086d2cfb9e99b190c986c846490d3352e5dc253e20cc14052119d0921286aeceb5f85f9629ed5476c64869ca52e9a252bfb0c2449c1d9f3b,
  0x24a5ca559536d6485413ee6af32b2908e54257e8c9e2a59554550915b9ea976b9ab3c9ea4252c83849090ed8c95d2e4654d5d886a1258d09334a92ecae971e2c,
  0x52cf14061a84cd484b12a59297da2a8c8fb4644c4ed8c93d4859341d38d53
         ]) (by decide +kernel))
         (chk 9 5 2 2 4 18 (p512 [
  0xabf21286876c2d0343539b3872c2d03a79654d459676a9a7a9a8a51173b506bed78c833a129321c42dca76d3c85a9e2168697f6d526869c89dc36c36794a36fb,
  0x4e54b3c872ea849dab713b4256e67ab43e88a8a33cc1d61b3a12a7c2c51a3621caf1836753e1642c33d8183c35453b6761dacf42e123c56f7f396524353b31e6,
  0x762ab7509363a2a1bc9f24d4657d8d6b03b50eaf8ca624998e8d9476f0938aa9aa1d3caa955a094519b41b0963a1d9c535674ee1a12e9f2ee2a768eda0c86160,
  0x46e5246c8697257e366aa2a5db3d3b9abc454d6e1636105e9112e9f33cc8a7a25d81ba9ca930e54f52667d5c6793e4244f92707ab8406aeaf9cce35b89b63c6e,
  0xd190cda684ba7c913143152ebb8a9658cd8c3569a8ca7465cbba7a731b858d51af83907cc9eb1946e7648414d5c962798ac2d032bf1ba0833d19454d745e650b,
  0xaa11ea86abe2628388775a0319a5ab21cb0b4ec9dc3456a16769cb29276e318b3590876d04a090dafa6b218d8ed435414851b4d67ac90cf46d0da6a2a435152e,
  0x749d41cf2769354ecd7abf8352c9d9e68b22b0920e20d5fc1a96ed5895346d2941d0b518679bc551722a95f4b42c57a8d2a1da3b617534a427e0e639268dced9,
  0xc5c2c8590d9099a94a77074bebc5550d9a96e33d532de523ce9e4f55721b6b2dd415bd533b60f4b0ee435ae6390d54cf33d52e52d4594a82406375f1725ba0e5,
  0x55e6a4367621aa7ced153b45b66a83a9f039e93521a53d0e4353e21b5753e430b21694b3d462a66a93f3b1da5da1a98a0e6395b0b66a5c55e162d9211ae554d7,
  0xbac1d5715753efb651da85d0454d9e79cd428e0eab8b629f21b290b54d6f22a75a626bd5e828d2ae42d07a0a9e
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 103
      (br 137
       (chk 8 3 2 2 4 15 (p512 [
  0xf4720651849a8e965fc1c9ab1259e161a68e1eb292ae961fabdc0ceb1d777af853ce46a94255b950d2aa9e9d7358283955f446fa3d4e557eba9ec0e3242d7f27,
  0x874ac66063ac75b24d72fc4988794bec476064ac64c18d7b6919618fb7c85d8dc6758905464bf8e8e41ba364e8ce4ba4415922556439863310e062fd0575a9ce,
  0x75a0a25df6192829868715a559761f24b7da0a972c2b709721cb6a723a57ed682a8c3055a4a51a3563a3ece530d3a284
       ]) (by decide +kernel))
       (br 133
        (chk 7 4 3 2 4 12 (p512 [
  0x793e90a8d7f0707ea476741d058695115594c34e57a93920a51515b3c34436ab21788fd155789ca3c6430d24672956f518290afe92554d721a7b454d1c866327,
  0x2b2589928cbd4fd3ecf91193bace4a505484a13c5194189b0f1ab922a30fd2a55e7709f67918952433913a3e521a99773b9cc86c8df60c92
        ]) (by decide +kernel))
        (br 125
         (chk 8 5 3 3 6 13 (p512 [
  0x15771929241d0550e33550972b57e1076f58ca61a2c4a9963052734b2aaa58ce8c9632917e434a9c3c6e6b4714758abe105a9c1e42293053542ee92b0d1e36f9,
  0xafa98bf24e1b299089d105a9c355940c91c453b169554853561aa2ca55307156415119196d2daaed2c91a52b18c949354a2994afa9c48e92a2c6c5f9625b55d5,
  0xa189f76c84fd0b18c976949da7ecd4a908335d16129a99cc83578735ec9f819990ac3255e4594d9c8af2c48546d3f0521b110
         ]) (by decide +kernel))
         (chk 9 4 3 2 5 18 (p512 [
  0x895372c8417e9ca0afd3c47e9ca914590d57886902fd3c47ec1546a983c8cb097e4ec5494645c8c22dfabf2322b64615242c8dfae509f829ab2127282be60f1b,
  0x52a6cb74588b81b944e48509e9c90a81a985693c8d30c56a9e1a11abea7a8cb0446ab6061e36f40d62a321a5f4ad525594e4a713665469472b57e20b7d534d57,
  0x8ca1a5bafea3d5cc593c7e9ea62e4ea7a9e62584f12b488d9c41a0a78a2327465d61725ba2c831060ef6f578b70565b94f47458855fc3452d0926ea63b850982,
  0x14ebbc0c27e0b5b75c644d6b2b092790893ab321a48356936728ab3d1e1a53d114e5613c42869ed5161284f1a7dbe3244454ade48a33279e88e9ae5bd1c6ba3a,
  0xe4389ce1c9d7ac154b2ba869e321a38bb9622c69e61a130523b3d938bf0829d1d51108b5fa22a3c344f5164ebc4a5c0c5fca451d422d69edbd5549e1b054860e,
  0x520690d2c8690d76afe221eb2140cf9116769e2bf94c1c788874846acf4ad2ab612064f4f1bbb1e25cbf27ed74316178d6e4eeb1ea78911b7a86474435825d96,
  0x74d74368e93890d3ced3e5292532778cc4276c3bc61a1515fc348a8586aabf17ea32be1b3b93a065544fa728b12aa30acd554741a72f539642415f20f25bbc4e,
  0x8ef152c4868e9aaaa64a0a51c76aac7ba19274167b1d29f152222528ed9c8ea53437a9215693557e7a554c91fb671726497657d63432ce78d8451a42ada3c344,
  0x1435543094f270b993a
         ]) (by decide +kernel))
        )
       )
      )
      (br 95
       (br 131
        (chk 9 4 2 2 5 17 (p512 [
  0x53243b4d3a895e751ea7d969209fa66a2d1156845d54d32c6eb29afd0f664bed523d50d06f85a4648d0755638f53acc921a6a9e266ab466a1a648f156d1e4329,
  0xeaaac34829e28d9cb4d236445d6cda3c84769d648c91926409d4c31ea7dd55224447518651d4c2704e2bc764989351a546094266a068e3d4519ea50a559209e6,
  0x5483eb772d1c649270a53e22a86a54d5534cd12a27cadbd99afb858e515a4190c395af268f2fb918c9395235b98f27ac91aaad10d648d556dfce5888f529298a,
  0xacf2346c98c64f23c6d65bc8cb0575546aa21d0b30ca4a328ad5485bf55e55c8aa329f1d651bb44551b4f95f3b10e49c442dea58d254a351615ca12b4af43c8c,
  0x748d555a525311465692a7692e7ed4d923f454e3c5710a0ca6aa368b469026f03b2052287142519e4458a92849b7eaddca1caed63c8c053a2ca398c8dfa3c445,
  0x259c51a7d5a27d1517bb7c6493aa4a9a2a93abeaa254cd22af50eda9a92b58c1b39515554993a7d0163c2c45b1ea99ea2cea9becf51467e9eb63489314241bcb,
  0xcabda92334e5cfc9e769f08dab4668a6eb3b67654d19889054655308b2e62a8d87393cec3cc45cab72d63249fa988b32622c32a62a77124e974f95e1fab5d259,
  0x79a9acea30de24513c7b1ca891663ad6534c946eaeb3a4f0d18e0a4c782a1a93880d153d18f1549e22434e51ca63d5c555ca31d0d48c5428cf31b2128899a31d,
  0x1177f59d270
        ]) (by decide +kernel))
        (chk 8 3 2 1 4 16 (p512 [
  0xd3b4faa71982a2659d3b0f69f7d8286a2cd1a6ad0438ecb7b38a12b4b94f9232a4b93bb960255d4d15a7da9a58a1c86905436cec351d3b15330e1a7da7e6aeb,
  0x35ca2a29f2b55f335234ee4253416361b3c8c9f29b3b29b479a851a7e86fb186d198ee30ed5b9452555513f47a89471ecf234d519d8a2aaf672d6a3d0c78cf43,
  0x1312fe2c4a143c3463c4c5861a88a7d011561527ec8cc1b395f246fd13185ded473b96112e5da65013f53e0ee5dc8d7b24d4727c60a5298d8491d
        ]) (by decide +kernel))
       )
       (br 99
        (chk 9 4 3 2 4 16 (p512 [
  0xc942ac85369ef582905565e29f81878bcc20e8cc8de6af40dc64147a9124850554962d3109b09eaab2aa52c1c80a1a48692b08b09eb7f558ed91abe162ae2727,
  0x3a3ccd6021e5ea2dc8cd25211da34c4869a6689de624266bcced5ba96af24c20676294f323278a071eb58f1a7a969f838ed3c4f5414539ea76a0a9d20ac11218,
  0x458e551890d34e56994d415213956e25dda6f15572952395454e8e529301a68405f3051e745668a95be1a0df6f76abe470715d1db09475152c6324551d465491,
  0xc153e1bc9314e9d334379214ea02af4343c9e63cd41444e56a8f33389720ccd80a7c2aaf342ede498b92c4674fbb63229c15d367b28a1ed4a94921aaadc3354d,
  0x2419766f81d3d1b44c789e6699153c4f334cde11b211b49d4441bcd651c2c2e93ab71f30d2428a9214ed6f05578b5c354f3d5150f27a9f23c4ed8a96e9d94f8d,
  0x2ded34648c9a6af0a8bc53f031e72308780a621e453a13191e
        ]) (by decide +kernel))
        (br 91
         (chk 8 4 2 2 5 15 (p512 [
  0x2ce6e513e22aaf335e7218389ec04f341c0dc4c9e51578a02654774ed4782c3456a7a989e625e0f2175a2620a2784f62d7fb7b1e5b20e2447bbfa5c2fd7e0727,
  0x8099a62cf4aabf4b79530d0ee45ab5f222c3b91686aab050c2529fa877287cb94d53150d41642af40e4707212445ca19276abcd32461a648d0f3d41479d2d5e5,
  0x474855322aa9a227c8f31e6e53e64286abda61728684f3ce42458d58c8ed3cc8ca2cf9b7abc1be774fa587c9ca4f1164b82e5a682a2dca4f4f1909bc66952414,
  0x1b29eb18b7a3305b58e5335e65151b2cf0d9d9211aa80c64908d5406328b40d06465050f31f8b29f2a74f2427e94757adf0d1aa94a2682be44f4f3034b915117,
  0x44c2ec8b899e7575bc7c9629f2bc57d3d
         ]) (by decide +kernel))
         (br 131
          (br 144
           (chk 8 3 2 2 5 15 (p512 [
  0xaa2b29378f5454c90de7c9e6296a4df5591ecf37ac8ca4a9e7cc2c20a6f419e664b0ca49ea2aaf586d1d5e14a859f305052c1511a9a8279bec569ea5cbc53ea9,
  0x78b92bca30f2f1544cd3e4a9a3693b943c5731512f0d1155c95a868f953d468da4e166445295a5551937a5d4152e8e9f09326cb2a59235394748c8ab5c91a9c7,
  0x1633555535111557ac368e0eb4a92e8ca0cf332586af1624d89b8883cbc519798a33ac97213110d5455e28cbcefe2b2fb3ac8cbcc82992c3578fb1626693705a,
  0x2725693c4d916972b2339ecb79393088b4ba1dea48d115ec770d348eceaaa5448c27aa9f6f92aa2e5f638cfb8ca2c7a87ed779837b945e6930d0eef30adaabe6,
  0x8d30d3924d0b2469ca9ce50975697258946538f95e47cb5e1655498d344bb368e29cc935cb6bd5866f2de3387763e4e10e71cf5057c877
           ]) (by decide +kernel))
           (chk 9 4 3 2 4 18 (p512 [
  0x1d1a1c4873ccc34b952294712b4c59cb8c2a4d521e466184ac34fd5884364661dbd4642c8d66ca480a724150d21a9c99b45918877dc6d5e524988f2f13ed3ef9,
  0x5c69a5281a9c4d9a68b18a618c530e7a948353148734d4e5f91a268d81bd2b550e56a90e15a6f30c8735e1a80cf484d0461ce49ca122461a20a66a04d554d142,
  0x9bd2e88c8cf335c8aa7e061eaa9d54e31032746c8d98691d45112465899b292527e99282d1c8aa36162f13ee1688a0a9f86aa42b4cd4b93d27a948ad4a4ee81a,
  0x4a3a4e3242d3b09e53e3caf93c14bf9316a9262c29752e4f114fc341357213ea58f6af35d3d93a261f656a7e361726a89ea9252c14f679abe4644d155389384a,
  0x4889ab191d7050763bb25861f51b46414f61316fa25c83b5919a386692f19162b399b27c78fb578a31f5928dcec8a9268c8953352e8d95f0b1f61d681325473b,
  0x70ac3c54ef3246ed37941455190f22a73d3354b8ca2b114fc0c5191622d1a648911ed621166f395aa5ec37953439dc6496266a8e438ec949fad585a767587ab5,
  0xa853e971911957c55aa09dd3e971932622304c92b450672fb8da7c13b57c64f54c511455e6a986095b194546f4f90544d15a3a9c28d860c34dc8c97538d53c4d,
  0x4b172274b91cd0ea30a591a773d8c8f30ed530fda99e641616870f63cd09439de4e54c4eecea9b562aaf0ed82a7a53ceba5841d650152cc7bae4e30428cfb058,
  0x172d322ca293a6a884d4c80a129d356aa274b97e8ed27476ce45b4ed45aa7
           ]) (by decide +kernel))
          )
          (chk 9 5 2 2 5 18 (p512 [
  0xc8ab0f39aa7e12fb0e52bd3e54842d54ed29f3113f0d9083ee9f2158c2c3c44c5e321284b1464799418ccf4fb4fc0e4e21b6140d672ce2b61a90cc443be626d7,
  0xf621a9abed218da7c9089759e1a8094b4863209fb7c65f6252869e67d9be475f1da48415e9f532928ca479f85abe8e42480cd44b8933253551d3e2f64fb950d8,
  0xa89be06404fb48ca34f48c89f48df7218d8ab3ccfb0d3729f259df6465e6772368b116a8c0c90a9e4552169a324841e642f14451552d4122280a87198190352d,
  0x2470915f1d7c8f92bc54e468893efb9a9312a70948c9ac44aa9da3ecf9988ed8cc2e423c53d2c44b885ae68678adf191e27aa3321135b6922fb45447521458f5,
  0x2e60b4d3d55b4250d7d90b79909434f5a48fba183cede86a46fb9e891bee332122a426428cb8c15f294e501ac96709f51a7b19425237d93d058d9e524a62b0b,
  0xca9295aca024260a42632424874169629af31e7232128ccee7a13f3b42c91c054386894c244bc366afb1e642e02a1a929ea1a26a85c8cb383b4b93ea1c35f6a9,
  0x3d4ac9431eb3d5656779b950d109212b
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 141
     (br 154
      (br 97
       (chk 6 5 2 2 3 11 (p512 [
  0x63b8b9464fd339291e4f14f4fe52d3d76bec86bac44ede3ee8633cfb27d52d72bc19f5340cfb48dae758ad8fe758eba3a46fb5f83facc894f55e23a64c35c727,
  0xf10e
       ]) (by decide +kernel))
       (br 160
        (chk 8 4 2 2 6 20 (p512 [
  0x395353316b9977a9dbc464ab3f62a60ad2a48bb98d5ca9915989f75b14b3eeb7437f88a8fe60bfc454c7485fe81c64fba387698a466aeff9195344d3148e4ed7,
  0x191548d1d27a91d25535853193bbc49a7a56a4263849a2c9957e2615af97d8bb149465314f5fea9d5c87779051ff093ec4ccc489d4e4e31c84c9cfb91afc4f83,
  0xef311da6698a379092b498bb49d5088f4c5a6355ad23e7a2b4b7a7d5690d5c2a5fe3fe92989c663a272714b8c9f298878bfc7f8f955a428c9deae1daab638c79,
  0x5d6ee2b5829f115306325d56928e13d4ec31315319afb58d19a3adf4910914b76aad8ea385c95b477d87d9da63d1cad89d0c40d2114a8ac6452beceba3cf42ee,
  0x48d424498a245094e9dac72ef0323c1454b18ac7
        ]) (by decide +kernel))
        (chk 9 4 2 2 4 16 (p512 [
  0xb1de67abe30aef3ee9666cc435d72648eb588d73bcfb324a156884bbd31728ef66cf44f59f13938448b12e5ae296d72ee6233523a1bfc9899b24ce58cbbd8eed,
  0xef5724615d8324ccf2795e6ba1dde21c50d4b8aab690921305eaff11d3fcd3818cf3f4ff6b8ff304cf47c4cafa26eb13e122a5a7d9e1d6671fdfefba39593ece,
  0xab59e4f4eb44e4ebfa3bec5d8ad2c5576b97f50e06bb8c5a975735ca5aa67a8d790cc4129eb3d0a324e33433ed3e465231fc55dbc6ba12559ea8691943503648,
  0xcb12ea89a24fed70a5a7daf2708b1438ca8456942a97f85496656b5435ceb1b8feb11229f6799b3d10e15a9f2aca9338b927c7ca1ad521a6a93e851fa868ee4f,
  0x74b9391356c8f50c4e95aa1a969f15a66aa42ec8952f0a27cf913a52ac6c253454e0aa581f43563878c83fc35195b44661a7eac54b56b3c2c59ebf99b50c6e54,
  0x5324b2ab666abd872a2a592362a0a33bfeee4f4778ef4c5134f5aaab5942a6c656a0aff1222fc82c8d567f877bfe7a152ff49ac42e2b1cf5fe9f20a4249f2a4c,
  0x295a912ec868cd39583156774845d9cac72ee878c919a5bbc525df270912b433966a5bbeae17eef9392771cf44f59f130c967855b1565454ef7f8ef93a26d70e,
  0x484b7957594b7d8cada18cd21cc7ada7c6
        ]) (by decide +kernel))
       )
      )
      (br 156
       (br 97
        (chk 7 2 1 1 3 13 (p512 [
  0xc8472c0daf290f1466063ecf51bc859f622e8ee56b9f28f22651e0e91adc3e52119a3d6432918e0eaf1ca9494f33e0f5f19a146c53b606899135845bb968327,
  0x7dc051312381c647da2644cfb67888bed0b4fb5c678cf51df691a270723283d3c9e91583a262daa
        ]) (by decide +kernel))
        (br 118
         (chk 8 4 2 2 4 15 (p512 [
  0xfc854a3364f3108d9191941d65444f54a85bdaea3bfcf59082960ecf3d4ef3fc83add27818ff3ed274c5073d4b9a29273ee0a3eca5a468ec1c7ddb4d349dcb3d,
  0xcf9b1ff4321683927729de93638a7dbc6b9de85b1c3bd5b7fadc7fd1e43192da2c52118c8f7f8c74845669abea3b4f6b9538390b3ecff20f0304a963191ea8d7,
  0xe240d4f11aa6ca469a47154a8ff3052390bd44092a255073ed6254c51a588d668ef20f1529e9382cd9e95b2907bac14779f6586a74b728ef3942cdca2ccef23c,
  0x10b5ecdee583a0620e8d2ae2a788ab94872a06fb41cf1b6ae4a9a065d54ba79051437f96e8aa0f033bc46c76
         ]) (by decide +kernel))
         (chk 9 5 3 3 4 19 (p512 [
  0xd1f72124642cff48d8e5bbbc515df2766840cfb52ab282b5cb731cb093bb6ab648d77a68f954d3ba7c1c7c8f93be9b5f51cacc9dca3550720e75a0ab6b163b41,
  0xac529f3011213e60e93b169a28c81c65433ed13485052332729690b0253d7548581a2a52ef6a8d514b1929e7cb14819de53c52aa6023e58b4d8a8559f6f9464a,
  0x889f2a4db488a02913fdaa18255b5cf94a523728e577882d143d50eafa8e9134cff9380cf215795259c1d2719791bbd9afb23262932808c540df656c81bece33,
  0x55a8e918af27e0e41cf913d9e53cd729b497f8ad51d8708ba9a06d70ff3e4819f24dc09763fcf952a7c6ba3c54cadc8c9f53e0eaf7a87ca7c88a4291b5d8a4f4,
  0xc5bb94d77a8cbb5d07818f5475de28e85957037f8415e2d33fe42c91437f90110357cb77f96ea65b51508d899666f57cef9d90335cef8885251a50bfcef49c64,
  0x71ff1338d6e20e80c15134f64e21d47404c713b2ddea80b5ce32167cc1c7fc4c3d60a98a03274cb4c6b8c17fa2a18e5b9aeff1ae81c9da644cf94c5e277aac52,
  0x134c9162ed139d8b340d1f87378f52628f1fe77aec7aca6be2fb054f51da5bc417689a034741c5193ec77f951405076b83e4c74fbfe7613e5d91eff498f94850,
  0x37add0b206d749c44d53809f3150b615b83a027aa96923d64257e06ff1de5b99e6b8f95244adf45da262ed
         ]) (by decide +kernel))
        )
       )
       (br 157
        (br 107
         (chk 7 3 2 2 4 12 (p512 [
  0xcc2733d4691bfd11909111fecbc8d531174377d3c72b2e45493c14b185a264155355dfe2ea85bb4e527b011631d779433fc22cad4f49f315fe3fddf1944e4341,
  0x121a1eaa698f217f94b5bdde3fd1f312267f9df4321a2bd4b83aa6909532c5fe29757778ef52e4f3d1fa948f585907415237298e4c52354dfe4c498a7a82a9a5,
  0x11949d1d20e77ca45ce332
         ]) (by decide +kernel))
         (chk 9 4 3 2 5 18 (p512 [
  0x895aab1ca94a845ba7a4aa0e51559af96541e96c920e50a9a242b742d074745bcc592244af31d0b55d04a7abe5794f63adf2328229652e1b639ea8691c9ddeed,
  0x3724d56efa0c9c2973111b2329e8eadc988ad1e33d5659e48d5f0d8393151cb77f8ff24672a0a485fe8d2acd351d8e3952916e7fd0c72af73d938e54a53d18e4,
  0xe51ca66bbc55ddf4b34cfd18aff9ea0a0eb3c566bcd24c509384a0b611d620eb72fdcb0138c729a6599c71918a6aa8a31c29afd26474bf52d3e918424fe639fe,
  0x556509295fb948ca829120e84c7494c8ddec715e7296e7fa4223321394cf4f8f13e4b4ca50b599195a50563d1c718ab2fe92a1a3269a16525fe119a4c351d778,
  0xc5f9568887a99b71534c5325fe82c869eb7172396464fa1238c91a5341425f27a90b4547ac85632a690abe3d445c6523a7a12bb0a7ca692a9a45fe53d4112650,
  0x9475de584278fe913fe0e44c464c59ea8a4f45f99b1d48e02534b32bf1d2c32984bbc595ca779c707a086f2ad2327af51ca4595e49c1c2ad26ff44cd32465fb8,
  0xcc192fd729e27cb3cb4abea583fa6e468ebbc7891d7caa677abe9e4f5571aa62d049ec2448cf556a3af915e67ac68ea12504af42592b394c1c3249f2c4ab27b2,
  0x8284a27212c628273212e35f88ec25014c6beef27a394e35456191877afcb1b243f69277aa73127ab9c8c17e779f29338e625864757089a4e3b5fa08f91931d2,
  0x1130fa45a474f4243ea
         ]) (by decide +kernel))
        )
        (br 144
         (chk 9 4 2 1 5 16 (p512 [
  0xe992c3ab8a517664bfc2af537fbb48e992c35b8ff29af93d4e547457e462ed232adfeed6385e5fe61d5ca6953534c57fa3b4f0529ea79a998b6f1daa7c2daf31,
  0xc9838cd31476bd519adbfca6af241d4d62bbc41e0677a327fb3eaf3d0469f2e5434c530c7297e59b24f247626324d315a7299afb5285be9aacc8c48d4d7fbb48,
  0x1622edd42c6a6997ab5dfe179315e272d04adacad30b769a82729da89b5cadb3c7aa263aef22267abb5ae19b4162bfe8e1ea506530756ced18a2837951cd7314,
  0xab6d72dcd30b17d9ea0b13ee474116ed383d4e9e296a7de4a7b35093141e69e9f15ec93d4848fa2b49fa794113f4f62adc44a9e2ed6f4a54a5050325412a7d8a,
  0x2629d71d282e53ee9217f4550c6bbec53daec314391ab652bb5ea2fc7d20efb504a09a655c746ba3a46b0d73290ef91a121f66498b235b583b78c5474e530ca8,
  0x2b585176d52b63bd66669f7452c6858ef8eaeb49176728e52ee8a668ef8eb148e8ef28
         ]) (by decide +kernel))
         (br 152
          (br 99
           (chk 8 3 2 1 4 14 (p512 [
  0x6206ff216a5c9da652c8ca9619d3ea09b55f394a5c75562ad9a56c7f474bb23acd2c646ed0bb6a8ff8a88f8e8adbfcef33466c542ec8f77c76822ed1d34dda99,
  0x27d395a62ecff35c7e945394de2ed16a11aa72b4e462030749c404bb7fb5493b34e517693a03235f8729ab2342c69ade3a1ff851ca6a94a35254cd55d04c1a1,
  0x80d351d1fe8d16e49aa6405fe93b4c27dfe71afc177233d5fe8a86bbbd07396328b06aa2d766b9ca25501355150fd456
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 18 (p512 [
  0xb4fb434b35d877cf50b52a6494907abb0e46078bf5fea99cb033b4315fe76bbcad9871d11d72b063ecffadc8c77876bbd630b2a677976ad88a9db5985ace82d7,
  0x437faa6ef40ca58f5395f7490a7bed4ba9b06c39488c9199eab34f1a727888c93bd0729ed38e8d360d598590d60cff20e868ef3967a43562ed10d7a8b34a98a1,
  0x9f0f59ea26bb22a55e268cd0428b235353dabd3e06534a6bd44069a0a5bad05faad29a7a9fa85a7c5fa967d8a6adb572ddaa629fabb7cbfc7a9da3eea6818fb1,
  0x556ef76adc52e467d97e14c43956ed3159260ca9a863ee034b324bf4f9153d5625c491a32a54a46a98b41162fb192a2bb67a54ca5adc76c9d765c421e96c91ea,
  0x671d3dde0f969c1ce3081c1d4f3f9c61170777d04a08c993aaec328230e0eab8eb93afe4611da9c559e0ee6199f03252324f1a0c1d4f21a2834b4f5923254147,
  0x942cc38384fa5227d1d6189f394bed3565516830753df2bf0de4c8c35f89f788c353ce38e8bf1f34f948bf1cac317ea7c464e50d0723a7c9423e533530cea997,
  0x4cc383877a32a7986cf0ed77aae5215b072acd37c8cf1e264bbcc38e8202e5a79e24c9da86c1ceb91d5ca09533bc2034177c8c779871142e4e2a610ee5a0c8d2,
  0xe333c599f30b282af9f7534f83574160d0e60d9f231f67793ef92bea793f1da5c1c8395a52d13728e54450b8a883a5219b3d514e391bbcc357d0ba09a727077a,
  0x24688a2a67b94c92468ac048890d444c927a035f16d44d3da9b068a8e5a78c1c8cf1324768b12c6a9cf54547646afd05de3e4
           ]) (by decide +kernel))
          )
          (br 148
           (chk 9 3 2 1 5 17 (p512 [
  0x78a137b54a522620ef54751177d3c7e82859e55d1d27819defb28e9186ba3acf2de06c35487daad23206a9bbc64a32cf109325de7a9fab724e7a9fa84afdcb3d,
  0x167199a9519a628c57aa3b497788116e7d99a4ad4c839f655ec2a58699f7073d68f491ae478ed4759ebfc0ca4a96818fb3f5623bc83d24fda090369c8d663347,
  0x4aa26d71d64659e464fb48dae2fd6ec3a4b9416e3fd1d23b78205497da33470a13c52aa4c8d9e48c89d04cf425fe16f535eca58b976e151d2f635c7fa0f855ed,
  0x1df277d94f49c2fd4f7da27614668e3ed751debf24ef5a282fefa4ed151542c8c92751d53a58b94657f61a08ab3acc72dc8ea9e7dbbc77b3c558fb5054b438f5,
  0x59a1f54b1a65598b418e8fd4743d69a3edfa8e91da285fbf51da0c1c7d9aaa2a3a23ccf81c9c7d90350dea62b5d8749093939de33cb7648d73bd0955884bbd7e,
  0xed05072463fdf667a834756be4244bba08f9206bb7d96d29a81956549664ebec7cd0dea17e6b9674115659bec7dd2dfa3f50713a7ea0efba287fd14f11f5413f,
  0x728a3e98e2adf644d8631c77a06a0aec7eb5c5060677c75720faf5584fb2c27ac0d5aa91e27dac2535771163ea9b4f29aa7a8b07296ef7a8ef2123d5ff4f3ec7,
  0x4ba7859a5493aec7ab26fe8e86bbecbf29e85aa681bd476876b252a7dd86862ca48d6d6b99295a0bbc918d7516a6bda8e19a779fa95a08ef84877c648cae5dac,
  0xed3ec7dc6445626a58c934d194ad8435632456c262ca15b4d741d2b4129633cff4a903451922e519a099e84961464d77dd0c335
           ]) (by decide +kernel))
           (br 145
            (chk 9 4 2 2 5 18 (p512 [
  0x6b06cf0ab6b84352e4e26e0eef059b4c8b83864bbcb79fcfda094f6190767addca3ec54df7072dd27143a7858bec8a9ab4193a0eef0fd40682a79077db957f3d,
  0x9461a0e33d412de0303222a0a8a2bcab444c952b02ef15e679ae83c34a29fe5294735cff37aee434d77790558bed522845091530ec6ac9bc80a326194f8a9d67,
  0x88bb42b64e83992294d5809ae5c63b410ab324f25286d32682b7778b1c9d472b6a3bec67b0c46606939de40e022dd9b4f19e10e7fd3ccf2037f8194786aee922,
  0x6028c9da8e86a956fb41f068ab3ca0adc459eaff819011f48b1625c95e4651178956315927909b2bd1a55a94809aa628d5314cd22d225df06fb15a6489141d4a,
  0x28eac2a495aef2b6848bba4b946aa8a64943639ca5355b195fd0441d5e678b7d1c21cab35c6f57a45f623b8f22ceb20e6ba44d37691530c51d664d8f55d9bc35,
  0xc4a3a562a3be8b191dea5aeb4958835e027ec5545ac8af0a12558e1f255c56027dbfc2ccaf80859c04ad8ca3a5bbbc77a4ea3d259a3fd4920ea2be54338cfb14,
  0x64ff7dd14808d531632063a55da3bd1b194062a4668a405fa50cef8e9611f2729fa8ec0440dcaa9c654318a50e9a7697749d4f514a2ab632ef526960bb6a81ad,
  0x1435986ab2cc638a4beced869fa3ee0a434ef8a95361966871da7d91547549779fe598ff63a8c5fab6839daa19c6a79ea3ae32778ef1a4c31debf19272976a3c,
  0xa6d651d4
            ]) (by decide +kernel))
            (chk 8 3 1 1 4 16 (p512 [
  0xc8fb5fa96e5a090138c58bb47295782a83779e885b3cfb41c67a0eb0d7c8ca0f03217490b6a4a06a5adc838af93f3248a2abf1192e60a232cf819f685b968ac3,
  0xaeb1875d254b50d8566d0421343a6c0d477f886bac52ed2a28eb3edcb4740cff0a52134d514f57fbbddb3d0bf3edd6718fb475caa490742c7d96e83c0c829f68,
  0x4d1de27dae47a86c776d04818a5b969ea19ea86867a0e3ada6648cfa1c35da51ca5bfdf7451de3acfb2646996e67c0d0d202a09c675c768e1aa62bed15101a1a,
  0xff05d9f65cc14fd8190520b0744ce320b196396150cfd8a875acd03293078e8cd1432fccd143198abfdde41c80c15193bd1d20a84afcafbedca287895f5652b5,
  0x11941482c24fb0eb4561a7abb5511daa6a12a5c75490c73bced3d4fba6aa2
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 137
      (br 154
       (chk 9 4 2 1 4 18 (p512 [
  0x19ab93186848a59ed4f425931129e829863ae4739678559a691dbc3f646829a681d3d8e2637b152306a6bdb8cd320a1dd4ea09f6eb20275c445da027ab1d7f27,
  0x85113cebe3eca71054b99250b0c1a75f869ca8aaac8abcd1e3ac229621ca80b5d87051aea7b249e95f0e56bb0ec22067b3ad926adac394ebb2962618c97ea969,
  0xa02bf2bad3203058aa2c1b5a63caa2466062747ecc523539312ba66c555145d04868d38199aa8a6453a2a94a462e5fb390994e9a65fc85fe84b1c3ec4c5f672d,
  0x90bfc52ca8a1a54cc4538bb52ca5d4e8e80c5466c85febf1da948c69c9215f91d64a0aeb1a6414873cd1ea084e957190f391bf47e982a9c5448ebaa794f17691,
  0x5fa4356f2871920660aac50dae5dc1451e622e6d29f347b0a1ad3156829a64a68ea98a95d5dc53b04cf4a5150a7a59a6fd9c8d31827d97669a2a6a8bb66ce4f3,
  0x42a8d4d924e4a782c0c4c5114a4d5819316b87dd9d6d9cd2d9f4714733e32a8a6234ca72ac99888a59052ac6753c6529a18f921b511763b5a60bb9eae74ba0cc,
  0xb595f3f47fb787e9da82aada65bd3b5d87ed7d6f819192ea5d6ba4ba923f4ed98a7218636a3b5d454a9ce6321f68aa
       ]) (by decide +kernel))
       (br 156
        (chk 9 3 2 2 4 16 (p512 [
  0x889781a3dae51c72a6425dca609a624efe8f0a755943a3d3d8e0c3a3c0c839e74f5b90524494a4627b0548f163d69283a9c415ca91922c30f52464688a659f27,
  0x8f1d1927dc845b5f7298187ca06ff1297d932264fbb7a97475d8b3976474f958529819053f5f7474b891b9490a52812e5d6cf246414c334e9e18298ad27dd1c9,
  0x51d53a7cf452d4efb18e4eb36425b4a1a8e7d8a3c85035ad162a47dcf4ad69aa248d034ebd44867acd94bfc395211ff6b538b3a79863f4e53e42e69e4549152e,
  0x9faa763881c5418efd40d175d091b1d037e8c73262aa73ee621578ca62b6a9e6aa344e95a2b523788a932654ab49d46837932799ac5955bd4a3947ae9032ed4e,
  0xe07290e59ea2a27ae54565290dbc4864618efd3e47cb8d0354c7c903a394e6396ea9c846390b6999329a7c1c7e8cd2aafd3d682539f62e4fd19a859fb411418a,
  0x264fb1e27e9f22ad4658c743e
        ]) (by decide +kernel))
        (br 157
         (chk 8 3 2 1 3 18 (p512 [
  0x38fe12aed3150d0de58cf5ae296d331d6e2fcc7a386ba8cbb1a6b764d5c234f1458449827aa358e7dbcc62c45ff2128e27911394f92ccfb53c599027fc1e96cf,
  0xab2feae79c544d97ea98d3505fa2fe1b310a0d750d8a9311c5fa4ec8dfe3f51517291a8278a2a94d3c539e2bf83b1c729fa31e53090f93cebe28c5d9c64550d6,
  0xf90a73e4e25493aff41ce52cc7ca8e839675121a5050d7f9ca83d5e62fd21a98afe1daa1ca4b797e64cc4ab94e19b4153d4394be5fea99ca4760f152f294afe0,
  0x1071ae83a4682a3af91770d14e5d9a65ba823e428d533e697078e8
         ]) (by decide +kernel))
         (br 152
          (chk 9 3 2 2 4 20 (p512 [
  0x3a80b268e7fd455d8190740d4325cbb9090320e50d934b1fe7692e5dc662a454ed29d23296fb7590735c4aa4259a9c3960e85afc40dda3b532c90c381c664ecf,
  0xe2bb404a89a7271fb072971d3958e23aad394c31e22b5fe71a4e595db5727a7888b2edfe93b547dd0e42bf1fe41cb33e6963b5073fcbc987191dafb04ac34fd2,
  0x5120676a1a574aeb050d8a881d048b7ed5e86ff10a4aa8e28cd38a86a92a53bf5f22aea59aa48dcafd4560e544f13050b1837b34c83af6e593941141544a77e9,
  0xf215a63252cbb1da8aad361789f7471da5bc7c952bb10ea3a594191d5c3f6968ca46c7a990d4546b96f15aab53a8f031e68c89955a4686b1c868ab48dfa40e7b,
  0xa81ca56f2aa55a7a8a995595152cb21435db47171868ed505fb2321a76a0664a823e5e2324f18aa66ae0b3a1d46455511e35fb08c93f6223e60f4b2228aa4220,
  0xb53d436c25de23478187e95f4068281a534b0d3a0aa2539f7477c834dab6b3ce422bafd17740e2b414445862b290ab454d3545fa86d1d8e40478be5031418a9d,
  0xfe0e1d70d27a4a51172b5c35e1a3f56641dca1af0d167474a5e2a09f67f93d7c2b64651e2a35c53d856f17756c4447976a888d7895606d8ad04b2ada4cbb4aaa,
  0x9389487ebe52747789a6d70a7a3a4e49e46c73fdbcab95763c69aae8b59dfa3c5433ce4255c919ca8e973211d648549789415cd2c282f9246e57e83c6d6a7909,
  0x4b957571f281b4c1cb8f40e8e79a1634cb5c0d6e1a69963c9c4990b09752d464599252cbb499a621d5624e77858e540e33476b872bb4d3242a709d6be0649a16,
  0x1152dc
          ]) (by decide +kernel))
          (br 160
           (chk 8 4 2 1 4 17 (p512 [
  0x750c7fb343c4d383976939e6d52aea9a86d7176938ff49de6f51ae7fbb43260f1daf8d53d47faecc90f97a99a2529ebfd7664d54fb1d74328ea598e75c757f21,
  0x1c9198e9e9ae0825935d167693d3e4951764d9155886bcf532f115a8d1dac93e8469573d498cd54d5cab94ea39523d58ef3115bc8f134cbb3ce7ad57f87c9ff0,
  0x8f29107a7947066c54c17f9af2941d4f81a4648d272947fd4d0311549e52f54158f192be15181ca60f1d18e15b2351c4f6aea3a96f140c78be60e153a3a474b3,
  0x6394b49d1559c8c2ba66bfe2a75a128382a64eb7157304f9454f1a39763d5152c2a72dd92ff35e0640ca8a4ea7a2b0735d6619a3058a31573551034ea0eb6bd5,
  0x4242ee0aa7c0c4060a34efec715341d4985afc52d570d6628a750aed558aa122f3673c5ae2fd071820b945aed0b306ae6990153e4e315af15
           ]) (by decide +kernel))
           (chk 9 4 2 1 4 22 (p512 [
  0x7b3c81875bb59e30ced4264ea7adc84a9ec7949293ec2436f7d9513c6a72731d0b5f8f922a9e94b57dda78853abe55c0c4a952a79f315518b5c550363ca5ff43,
  0xdacf53d6e22af32228f63840e8e206c5c15239392349dd651e3acf21a33d7f19f770b72ae067dd1e0a79a3e7a1f72740c8c90376986554f9525f63b4f593927a,
  0x52de61894ca0e76d1eaf212be15b03a5881d1d5fae9033c6ae4850d40cb0bb5a61a6abc85034eca5ff3d2228aa0648c75a0749455511da7ac859e46491a0a7a9,
  0x92140e0ecf02dd8a86c0c3b6beca99f21206b0b968e48c60a3ccf1425b99f0321ab393b5e52176fd2a622a8b29dfa3f5e2f914688a0e48da6445ae1a70764976,
  0xe3051ed78c9152ae246a7b4c5c9aa23afcc983881c1d9f218e8afc8469d3d23079a5cfe212426be8f2434f1a6a95b860deca95f97b72c9c2eaa4bee063ae4ea7,
  0xa9232b4c93eafc1e34f2fe0e53cbfa3c9c759f2819f6cf11148e0e1e357444f31e6eda3b5e420d378c8c918fb5ed7e4788f40d6f2709d40e0e88b3c918ed4459,
  0xca818b7acd1c1675f5bd4b2fc57dc6fd86a0e41dcb23182434f15450382a12ed24672bce4e3ccc948c6ab4c799a63cd9229f4b91a5c79a4669992192d3a7adc4,
  0x610954851aed0c78c9e23b57f5d18f4f8abfc394769f23e5e34b83a2a41d156b84269f6b19e33d766998d5a4c1544d3355578687b2a2bbb0dcb5f09d3054e585,
  0x30e0e869f2bf09749d4b3b47ca4ee56bbec296ed44472c66067c96d2baa5a222b222b0a975f1ab497d95f4660ecf055d7733d1aed4360666d0733c86ac4f9909,
  0x41c839078a9eaf11aed330c3e62a81881b0cedbf903434c71da789937f93a3c7ca42789da23ac31fc5bbb60e3c47a9dab793d7c1c6f593d3c
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 157
       (br 133
        (chk 9 3 2 2 4 16 (p512 [
  0x3c85296988284f1a64ca029f7dc34c717baaa9229b0d31dfe3d68eed0eda4a434193afcab94329255a32c7039c763264d5dde20ae54864e15777c74e54660309,
  0xcf2929a86c85f620cff0ad57959415ae83a8e7fc347fbec838fb908f33f507b3d25db271f68ea8e8c860b1c83ca51d3e62a10abb53d471f24668eff33e422326,
  0x5dac6d7262c755ebb2910d7a8adc14cf80872a927fc1ce31cb01063a7cff83a9290a668212b0d21aa0c14b120a86a9283acccd20e214a32c469d161b6720e3fe,
  0x3cca68a6b1c6bd5dfe2a6d73fe9e2caff02eef1deb3a3bb63214da7ac64bb4df63ed9f211f26493141d49394ef292b11decd484aaa62a49927da087fb4df61fe,
  0x53c1353e76a9e67a8ca299e41e2a7eac4465de86b343969e58b4c3bd1d788d72c55341d47286aec362a3c6a3310f12e46397678d253177a1a828c735cef39505,
  0x141
        ]) (by decide +kernel))
        (br 132
         (br 119
          (chk 8 4 2 2 6 16 (p512 [
  0x69193152a9e97f651e615dfe25cbf4f9636314d79d2df62cb192fc4a94a4a5da5a4c141d8b3d17e94b946497e79c746691e9f30a534a5728c17694d8eaae8327,
  0xf7790b1b1e4c5da7d115f8cd16576d251d3955517e5584ee248eab4e6c894a60cf632404c51939ec84950e53b6ca808bb33d019ec6433c9f41afe96166adb94a,
  0x1193ac6495e7599a629412fe52b714d30486c863246682c719a428cd4b8832bcc75f8bf648952fd4594a97073ec5646095b3d2ad2a1447f99e2149555976b0a
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 19 (p512 [
  0x1c9e1a52c86c9c9394d4a51d0a393d7e1ac928a4a4b322e1a2aaa32c69323838af7d84e91653c349e89395f0d275da49dff073ee322b5010bf86adc7cd5dd6cf,
  0xab5f8519ac7f1a651d6d5e9f07f5bd3e91ace4e1634f6ce5993d4f96721b3d729692335b544b19e73da4c9c7289fcb94e59d2cb1bae0e41e9efb0bb29c59eaa9,
  0xf3242e363c6479849c8445c8dd62476718d1951961314639488f0f350d2a4a4ff434a312a728ed5e29c9348449ad75f5fd9c1fca386a0a5366a1830d1aa4aa44,
  0xcb722ca78698a19b0d2aec54fbfe4229c27d8b210b3a4af6a9c1e9e2c51d49c93a6a6293a455274891519a82c9c86a9b2119a9d4f8cd24686d8576ff1653fe42,
  0xc5857eaf9272be7a24c219229f75c349395e60d3d52dd64f4a0c8d1d728f359d260e5554d4f49eab660a049f1aa41cb745c8dfe4f430e9fb7a9e6a286af1e62f,
  0x294b57e4616f0d1655e54d86a7aff938b775d24b1992769d625ccd7cca57f07091b960e293237f82b69f7f9c72753d1d3ae6b01292a5851dfd5f2fc76a7b2748,
  0x96f95092712a8ea229d48c0faff3b67a2be7b94a4628e3b0d649450ad7cd547c876d55678687cd555b23445151553fe1b2709328e1a5ec9f3964f3d09f2dec67,
  0x4a93a29cf9569234194b4faac2562a53642456521a69522e46c986bfc52c8b3d87298e629bd4a3e4f34c866bf56e1295895a8ec344c96ee514fa4a1ab31294ba,
  0x23c56a7c58b1c94a4690adc1c5aa769e47c962334c12c57650d4d485272dd5a2464ab55290ca93ab522132914853ebf18e5b94b25315938b1162a391a84318bf,
  0x3164293895
          ]) (by decide +kernel))
         )
         (br 125
          (chk 9 4 2 2 4 19 (p512 [
  0xfe5c163b7ab6af24dde4f98a1e64fabd67270ab2b93e68cf352d5e5397e9704fd8c4fa5ca357e4e7f89f69b5e323aca597e624f39e93e435aeff888a6b4e9f21,
  0xfd2cc59a9d3f0d9ac9c1fe852c64e24f6bb3a6225cb3aad7e5bc49d6762d2cb19e80ba7b21712588c54fc9e8635d3909f2be8727828afa2c6327c15b4db79e64,
  0xa1961a6d14b19639e886e5d73a58c1296af3556252d6366c65de3fca2acea88b37e98154477acea3d34b33f56229cbf3bdaa126d305fb4d26a38efada5c2cbac,
  0xd5f8f728324eb4994e63e329f1ca1ee4620aa5c353eaf598eb2fc5f8c11cd63b0d24608da605893542e584d558cf44a549b0d2c788eb58e934d1669196524cc9,
  0x6d310542883a7c8f58a75525354b25d070f63594e4f05f0950151a8669a7d5e2bc69a475f12669899a590a2bf4b435058ca7cb1a96759a664cfe13ea59ac7f29,
  0xc6b22cb5f574fd94a56ce161609d6d341c759065189d10675b06921937fa8ca720e8a7f17f0115a429561ec913fa02970c15190729dd64ba653e20f8f27ceb1d,
  0xa9de75cd40578f33da783abe7f911464a392e77d15d7231f24d622b79a641cef396324469641e1b29159337126a8d73ad074a8239564bafc7fa9cd729aa19fa2,
  0x147393bc7
          ]) (by decide +kernel))
          (br 140
           (chk 9 4 2 2 5 17 (p512 [
  0x167275883798abb1d7b16f49e9aa762876d34c1274a70a53d69e1895a8b29aef30a8aa7daeff9089cc1cb7a4e49cebb8bbc9ea03491de35dda31d4e45c864741,
  0x9cb1c91aed4e5ad8aff90d3c5f8b9a8641d4353c9dfe7193d2b73951424e0e20275afcaf3cd4f27728e54e4b9a7b2777872e35813d4c73fc569caeda48bf15b6,
  0x74d5da06a5caca4f4a74fbfc79b949aa0f538a81b62a50cc13c58f353bc779ca8ec1e7206998e5db54f598860b1aa6a753d2b5ae09d9ca9ac70f24e8d695768,
  0x5e2ff3bc41ce582c9e724142b6624d5759e8952b53533565a68a4b5d5b18369cc672ff246aba62a69274c493d352386bbc9e8c76ba629abce42ed0c735dfe839,
  0xe95153839e6b2a929eb941fe9151cbb35e9a949e6a4b1e4e524395635fb0ab9a934b169bca9a72cf4a6b35de172788e5474eb57aa6126baa8d9f070b19a9234c,
  0x4c560e6b90713eff3d433d663acd34fb9427dfe79c864f6b10791935525fe2ae79cd5292a7072474d1622452a3cd072958e72a162a5342794b416a64f4a98c71,
  0x504f91f0533c319636393eff3d64e3fe630d13e75a8eafcd40c793bfceb86c8c15f5b38ca5ab698bccc57fa1b21262435313157b29257d1cadd7e422cd2912e9,
  0xbb93bfc7993998a0213eeb52c83cf64ee
           ]) (by decide +kernel))
           (br 144
            (chk 8 4 2 2 5 17 (p512 [
  0x327b4b157a5a3a88d74444ffb195744696ed505df2708690daba72ff3be4614d55cc99ebfe82176a727244bd60ae31a66b93e719923d66278891bbcb9889f2f3,
  0x30aed9d3d0634d2d6626ba3d54727cadad9239e98d64a644157e58d5b4f59291a9e1aa495b15a4e9634d1e25ad11b3a929924682a9c3c5475f93f43759ae4357,
  0xb8afca6b24b29ab5f86cc482a92354bf5cd493b4b89ae35ddabfd5e1a9e85bcf64754d50ddb0d18eff7786abfc4a61a7fa82ef7581eab16b5de7f971abc36632,
  0x53a9a75953356bf5b2d6574ed3aca729ac90a3649a75f86878c55eaa0cf4455460ed60c14f15b6726a9df4f2d609ba6c154b86d2478a723c5396b8b8d9ca6b1a,
  0xed54d632ae88ad6d329a88b24758bfa694da2c14a99ab5f1ae
            ]) (by decide +kernel))
            (br 147
             (chk 9 5 2 2 5 20 (p512 [
  0x46c7230a9c455986a7aa4d2ddaef064c1cf38e8c516394d2561115839e6a4bd58e13e8e93d27b1d5f99291c1c53abe5f92380badca2bca589f48cc98ec1ddf41,
  0xae9494b4a53d4560e9529a8394da4a528aa3ac73cdeaed091a97492c2abcf61a192e5476224054b3c47a98335444445e280c76d6254a4a528ea2283afc435394,
  0x2bcbf3c559639025352a29b59b38cf3feb618f5548e530d1ca59cc75ec52d9278a465be4d4d869fa246c794d24a4af6589e73d839532e483a9b4935d29292a18,
  0x19a52c66a96ff604e53ae1a80a7257d4b9ed248e9928295f25c18ce6bf4161b6b83a9c2e59e5b9435cd3d163aa953a6a969ed2432ca5fe6b8bf284a2a22a88ff,
  0x70d6390d1fcc721a9350d3e09f9a9cb15445e627cb710586a92d338c13e1b23167bcad62793ebf7595b585451fe54d635f92e649eb0d1fe3d51d3957ec71ff23,
  0x59a9116395f3fc49d8c9f2cc5fb3e0e3acc934cf31e6f572dac509892476354c536cf795ac255232a57e55a9638c82a9655b055b454b0c8ef2b598e1a24648d7,
  0x32fcc927441aa2a395a951565b8ae811828aa7c2a6033531c5f8bf829427285328ccf2fe02eb2028ea22f309fa894b33d3a6089f13eb7325fe6b901414f335cf,
  0x12
             ]) (by decide +kernel))
             (chk 9 5 2 2 3 19 (p512 [
  0xd7687e9d677c347e9ae71a9c8a9de7fd3c869ea77bb6463248a9e21e2c70c778abea6ed22a919934f21a53bae0e1faad4f5491fe98a0f153bc4e5dea4c768329,
  0x7d1531d7e829e243472c1c51e8a9ca9e76bbc77a2ad71454e60ea18fd98b1e462fdfe2fe6b111633261a7797e7885fc362a45452e2ac9539354453d3d4efa790,
  0x82bd4394a783cc47fc5439682aec06724343e9a71541dc614b31c9986a728ebc5de2028b394515394589cb0ea728ab7ae91576bfc6061aef27a77d05d72322a2,
  0xafb71262a5a82f9434296a731e1aa0a6a82bfcf37e90115d2a61a50d577c8f550e8263bfe2a14f151fb0d3c478a83070f183a2acfa2858a3b491428ed04a723a,
  0x66f0de2cdd6a5a7ca5adc2fa5d4e27ae552682434a3a7cef1da1af31b034172a03155f8fd1fa812ccef38d0d64c7411b0553d41839e68e94733ca0a635713163,
  0x4f976a33cc5c8d351962d718b531da69cd50138c62eae7ec3433d4b869ca28c3c61aa09e5551dac75fc1c49a2a544b945539a78639d
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 133
        (br 152
         (chk 9 4 2 2 4 19 (p512 [
  0xe6ed4aa7486b14f21af551a7190ed7f9aaa3c8c6bc9c3c8fac524efb5d87ca2b4f1fe272a2bfe4677923a3bb48a8fb454f264a654a2eca7a467dbbcacd1e8721,
  0x86a653e5da02c793afc3ff0e34e322c6a7c1c4360e7fbee4e514a7c54d728a8eaba61c8c2d94d3351d4553261d1cfbaa891d354713e5894779bb43e87d869721,
  0x1533c7eae25dac6c7a187f9dc9531c83a8f45918992936351ca99f651de269a543ecaa69aa43c95358d4660963698d35da7c719da34c41d82b19a634d6266bb4,
  0xd0e2a31cff1dad30d78198f2329b0d1077ea2a23e1a455074353e67d664eb104a68abb29ea18eda2c0d157784e8f14c9dac793b34cf8bab1d1141cd38aaa21e3,
  0x61ea83ae655a7cbb638ab2b5aeed20667a1ac3b3c9c28276bfccf91a3a504779ea55aa653ea2a394760e8a51e73234a543286c1c66063f483b4d1913631e325d,
  0xc5350d58e9253469bb55d48c71a024c9db4163886bb4fd3edae14983bc59e40cb4aba5555d7ea2b41434789e6574d54550d3c52a22b0d40cc73fd469916383a0,
  0xca0f1d46467a521de649af15a0a32454265def14658e3eccf35d77431fa34d0335ea251cff41d6334caeb1c404cf41ea269ac7675186bd3ca3ce4a7a8f51acc8,
  0x1e2ef43507192789a68386bc0cef20f6d436ce951e286a0ea32c69
         ]) (by decide +kernel))
         (br 148
          (chk 7 3 1 1 3 13 (p512 [
  0x70d772a06f5206ef127818a79df4d72abb4991890abc8aaae48dca525822ed574750323aad849f6ef191aa9232b4bf7a9f6ffa1d0440cef30ce5a09f63fe8719,
  0xb1d6d53aabee47390c15d9fe6b9c6b18bb40d57848485aebbac6bb3fdf661d0c8398e31dfe47863c1cfb58863c1cfb5191d1ae60bee4241d215f99a14f57d550,
  0x909ca39521a7c9d632425f87ed24aac8e0e7ab0d090af90a0eb09ea484b08
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 19 (p512 [
  0x453969e21cffadbece3aac9c78993282c9accc51aec38cd1c41eae2c676bee4ea791941c8ca0f5734cffa394749dc749193a38f11f4c948ced778d77dd0e4339,
  0x83d1e923d4cfa1c14a48f18cac47aa3283bbe3a30cc7202575074058eff06758e2aef2331d20f276687da3219b63adc1c1aeff8c98b5714f7d8cd314c32fa669,
  0x53ccfa9aba3f55d51c048392afb02d214d52a4cfae94a3ed554057253d01155405ae679f4a6a654255454d3f4113301638cf81c164e41ca38d731dea31d8a232,
  0xdeb49a0c9ccf869d4c63d6d610a5554de1650e554619f7597e8f978abc72b3e0e554a1a0f5977845686c741dfe18f191f2fd187033bc1deed30e3315588aabf4,
  0x14855e5fd3c8a9052d75923a992beaa768829f67fb16421f68aa0b553d50114d3f60b6172c1c614f3584fd729da3ccb91212feab1d838fd474bf8085197f6751,
  0xa2c2cf51cbf1553ce424761a5fc1c5fa0b01618af1ff674147fa0ecd13e7fd1c56b4642ab2a69e7217d9531fa819cab0c8c5354772bec8e9ca415f690a024150,
  0x396b455ea21abf21b591cb05808e5192a3a0eaa95a40d07ac883c15213fc7613f0723ca6bfd261fe83d9d475fc354f2b6aabd45f85fd54acd5e1a79a427ed25d,
  0xce4860ebf2329094d28ec71ea4cc56c629f15121b39ae7895da9d36061f64658f6323303a2bbc55549445fe19ef1396d682866d55612aa86bfd1d3cd4f524e58,
  0x2120690859c55215592140d734f1f2789fb072428a836c660634cd72329b1fc90abca9a8d2a45552ff1765bca150d5baba023e4f13f60e4068ec7202404bb31e,
  0x1
          ]) (by decide +kernel))
         )
        )
        (br 144
         (br 161
          (chk 8 3 2 1 4 16 (p512 [
  0xd0471a32668e33bf1f4d1e6778f33be9aaddad5348e122deef0cd77bccc329c438b3a1cef9193ebf12979a462eca33cd6b3b9de176f34f8b128cbb86abdf727,
  0xda9f1da8294e8c92e20af54fade063247895a132c1394f15f8a3afd3e48d4b3c5df0d0c513e5fbb4a782a071975864bbd19445e62aaef29f0310377bd4f37186,
  0x1a3154b53c41b1df225df6ef29ed755c19b5551c67dac2ac56efab3abca391bb61a1daef25ca754c7a9e216658bc5328c91925d4ecf192414c94c94e2ad0d3bd,
  0x4149e9454c42c696a3bb6
          ]) (by decide +kernel))
          (br 147
           (br 113
            (chk 8 3 1 1 3 15 (p512 [
  0xf9c94530e2347109a490959c9ebc4c9b1a8ef31234e54f41cf34c8ff1770d26a7f9e6a91e6c75390d61cc43154d9e8275925d9e683bfc23a1aaf538f32fd8719,
  0xd54e436132313d4343f9465f95e990c981a9dfea9aac7aa7a3fd574453927a7aa075d53915a7a1247515314f51eac7a0adc4e60ec310360a4640cef3fe9a53cf,
  0x9ec24aba9abf2a684b24649639e9ea5f8bf3d69341107a08f13fcf529a7aa7b0d4c90d14d86bfceb3
            ]) (by decide +kernel))
            (br 152
             (chk 8 3 2 2 4 17 (p512 [
  0xe41de6c3145839de668335de86a0e53ac4c39194d0bb91d6d4b7f8cd9abec05c83a642a74d86a2aeb7f88ca9a6aa0eff3ac7fa0eef9184ca4672d35597da6abf,
  0x72aa518f55d876d4cc721ad54b8a94355648ced41da61aa86acc42adc7fa0ed31da91a0e799df6316e79788a5c347fb15921a65568eff4d62a991554d4ed81a0,
  0x6251d578a846aa70352bb481883bd4ed35ceb1da7a9d6cf20ed51d683ac64648d03798789e6f59a9074344ec642b53af10318ca46ab31aa5a7279a0ec94d5fea,
  0x3ddbc58c0cb713a468ef20691c34325ff195584fbfc4a99e81dacd75683d53aff40d6e1d6699930d15b035d877a9b0d35a5dc0d
             ]) (by decide +kernel))
             (br 125
              (chk 8 4 2 2 4 15 (p512 [
  0x9b36c6312ff30d5f1a78d2be4f9fe3fec617d8285ad8cac6417e33050b38cb35622aac34a69f392127fa528192357cff9e905334ad10361d3e721ff3d4a5e735,
  0x3291abd0704ad3612cd29aed1fea5a52f59e97d525515953d2329ed2ced3368af323240d8679ad6465fe2be462bcc33bc20e82df4bed76aaa4a7a4911982a7a7,
  0xda2c72330d6b415ca57c2aacd3252aff252174c5295ff4b1ae7694ab11da66c8e7a2fc69bfd231fe91905a7c668b4d0af53507aa88ca977d575ea6694d7694b2,
  0x5153d15f56e8a9ea1cb3902918ada28a0b25452b4cd4a93d3254154bfc4f5926bb0c41573514f57fa7c24c61dbeaaa884ad25
              ]) (by decide +kernel))
              (br 140
               (chk 7 3 2 1 3 15 (p512 [
  0x753c76bfc63a9e59a7d4a127411a6919e6a71e6ed1a6799daeb4eadc82a7a18e81a96b9ad683bfc4fbad4e76b34a999e5fa06273073ae46435da2bcb751de6c3,
  0xed397f97391bac72a7227cff163a0926fa41f26f30ce97dfe2561aed0bf0ad729db7da0c241da9729c86a0685569723acf3588851e67fab4c92e4c54f867c24a,
  0x6729a4a98eff3d4d734c3d69e4e5fe82c0ca989f2
               ]) (by decide +kernel))
               (chk 9 4 2 2 5 21 (p512 [
  0x1a778389cc8cf13255221b0324d3ea77f84cb1e4fbfc7fc8c558af34c9f7a8953c4c983bcc8390d3fd4eeb19275a1ac38a84ab25031fe554e586b4c83afe133d,
  0x870720eef75853585a0bbd5f27cd33c412f41b1abe30d4d48d41789a664c1de6314d50baf51ea3bcfa9a94d86bb43ccef91a9a1eb418394d40e1a991e65361a2,
  0x31b4659a96a783853bc4ef5047a9de334d763544679de2a43e9869d17279788ed246cf29d56b10ef78a4735818538a75797f230f54fc0ced698f10c92fe3a2fd,
  0xd043fc7f93ed323aaba0929a2bd42adda4ca3a83992ef79923554f1246a3bbc91a9e61c1c48cf17a9aa83bfe7217ead31613490f11f4c312e518d55bd3261d04,
  0x4a2a735530c78acf0d75b145ce063b5de7a829ced86c8d2947448d4f4a54e3c5867fc1cefa28919daaec0c595ea728eb8ec1c91a9ea5aaea3bbe8230c19dca8e,
  0x5868d748ccf206555657a8f51233c6aaa7a2a7307a7ab4554f139547869eab921a282539fca32bdea50511435de2b50d7f8a3e15232a248e7264c1c64c36064e,
  0x546aa3a9912a4f952a7246e5081d5ea2ad8adde44ba46729654f4552ca09ca66ce4394b244c26aa40c535d6919de3c4adc8d322d70715eff538992a269d9e074,
  0x5b1e281d9c8388d87450e55060e28aada5253c1e4628a14f2334e0f5523a33eae83907574eda2d3e0628f4f56e7234cafb1b4552d3979bd4a589734cbf474f13,
  0x1732fcc30e2256ba2fc4fa3b07538eb1daabad7733bc5b9e269a4707ad9072e62d6bcd4d7e788e527da6eb2e683c0ece1e30720f
               ]) (by decide +kernel))
              )
             )
            )
           )
           (br 152
            (chk 8 5 2 2 4 17 (p512 [
  0xd6794f7daec4e8d31726a9f4999e99aaba9a3bce540cf5336322de558ff3bd8a66c0eba1ff032c47fa0ef919e6a963195399b54c7f8b177c0dda20ea9c0df6a5,
  0xa26bd3c41d4f7a9dacf819e640d0d2aa990799aa9b4f0d7324f2ed7fd5cab95735c6a88b31c87191aa214d5abc34a8982c57fa8e4650311a569aa993ac759fee,
  0x4b15381a969d1caa8b1ce3296ff1ca7a9f2589e69e13aa9bd4cd7d8cf474c95bd87070fb1ab19476be3fd07b38eda3bcc3ed0341cc3aace43c8f51e69e1e5862,
  0x8d3adad0ef6490d6bb5a53eab030d73caaa555aaff1fe6bbec3c9
            ]) (by decide +kernel))
            (br 156
             (chk 7 5 3 3 5 14 (p512 [
  0x79ebfc3c55f818d7045a7aed56ea6aebd4abb8dfe2bea3c0dde23af58390755587490cd378ce7986798b5f819193e55b7798735c59d49a9ab70519aa9c1dfefb,
  0xaeaf40d87072ba8ca827c872a3b5b4660eef2320b353bd4e5839d677b3c63941ababe5060e14ef50abd0457a9eab193b6b6b38b3d74ed1daef155539af194550,
  0x464628f53cca5af9193155e3d43d6aa62abd19a08466
             ]) (by decide +kernel))
             (br 154
              (chk 6 3 2 2 1 10 (p512 [
  0xf5534aa9ae7da7aa8853c65aa2aa639af1938cfb799712b62ecad62a2a6b9db19abbfc9e86bc0d622335f59d4b3ede6ef
              ]) (by decide +kernel))
              (br 171
               (chk 7 3 2 2 4 12 (p512 [
  0xf5ea1f34f2fc6aa52b7abd5a0af2fedef5535ff5523aa6b160e1caf308bb795b5e5aa8a99a4258aff29e7fb5cadb26bca2a66a0ebf8c862c6469c1d4731dc741,
  0x3b484a9f0720e86abb4708aa52b7bfe068e95b40cf32b672d354508ed
               ]) (by decide +kernel))
               (chk 9 5 3 3 7 21 (p512 [
  0x9a8f1914a8aae45351d83a92c520ee3638ff0a5cf5ea8e8aabd51d2a387578957f8af1eb4b3258b0721281bec1feb7a78b757c64a3aeabf87fa0767a6bbdaf41,
  0x52ff11d839fe4c979314991ea7ca5e9659cc4a0f47819d6ef5b8426ce34d6eff1473e4579de97214a9b18b3af2d511db3adeb9a5c1d7e394354e5274cdb79075,
  0x51ece3c4b9354e52fb458396360519a6881a2b6753d2f4b2ceeb7794f3d44a5ea7cb4c798f1a5899295ca1c66acf5f254abd0303c5a6ad839e63d6062b5f241d,
  0x9f6871a62976f3c435aaad5192c52a55f071978c919718e33ed9761de60f3b7abcc983a9dfe10e78c1ced3ec83bfc8396f2934db399a192f310743d9ccda3c0c,
  0x79862393697b787add49d5154d7889eaaaad2e51d54d8d5e56ca281ad5f636a98aad32479c754e2067cd3c2cde67c945535e2af1eaada9e64a3aa3a9e96296a6,
  0xe8d32bdaa8ec1de615a618ce72c1cd72be53dae41c0cbb1f25dbcceb17583a9a5f8a51ead7818d75d9d6b17dcf43e4f13790e27af547606b795306a9e68b3e43,
  0xad860d526d1545932ef38eba14556a3aef35c25e1a81903529cb4d3d5da58d4b2c6992de94a8aed2be29d5d2bcef38ece5e56eff14b768ff264ed7a8ed8cb5c4,
  0xab454da6e53260e52e22b71a688afc8c8ff29e0e3be223c478c0cf559b3c2dc6f544ff52e0e8a8ff296a89e3074c94e3be22d7a78a70a7838f93d5af0352ce33,
  0x6c681c760e5d9ae35529334448af52d5a8ebe437b9472a3a22d5e53bd45588ee0c3caaa78d3511818c4c1d5fa5bbcaf9a62ed673bd07a6bfc699362bc4b9a678,
  0x212ad3ec79d2415a4ed554f34cf383bd4768ef3b61aaaa9e719ea34e0e35cf541d87470af3c5033e4a5b142a
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
         )
         (br 142
          (br 145
           (chk 9 3 2 1 5 16 (p512 [
  0xd1ca488e59ccf428e0e88872cf53581a2a9cd15da29b15575474e428d3272a07270d56696240e9a83907a295b9cd8e822035f51c98a6a9ca64a3a0293d05d6ef,
  0x672ce60e4f5011625f95a9e93d8c8ad80c9dd6cf11181a6aa28b4a4ea1c5545aa9034c5390aad9ccd4cc9eba59d6309193a2a45672a327259e4e8aac44c606c,
  0xe55fbac24f492c672a79279a8b10edc194eaaa97479894f4547aa9c7a987391ab1124eed9e8ed14e1ad1a5890652ced2c64f3d424fd0a73f5552e607310b12e6,
  0xd3c1aa7e9f2a12e58e868f554abd622bc7e9dac718e86a34a2a1a992e48190d5786fa7b0d47070e27e876a02c72e682a3876b94f99895b9eafc71a02535014d4,
  0x83fd3c81a627aac5e6d7206cb8c7c9d5e204d549e9e394fd8286acc4819033e54e3e533551317e8fd93b0c578af59bb509668fd10337bb4c34246a9ea1f2c7aa,
  0x555013d4c72034f0a79fce36687f2bd62f327aa6aae4f5553788cce44469f3daf
           ]) (by decide +kernel))
           (chk 9 3 1 1 5 20 (p512 [
  0xb4cf27ceb5f8f13ad4366d4ca19d63b59b473cc3acf14f9e621af1b39074257eb10b15068e7989ca8280a1a71d1cf34c824aaccf8488ca5d434350376cf5df27,
  0x6093aa73b63241602cf105a6af227da66094314f1950454d6f077284fc066abf758c741d030c328cb1789936716283a9e57a6b3d0eebf718a1afc3d50d789633,
  0x618699db3dafa3c66a0a187515267aa1a7c8289329d3a69903394f344461c153f1928650e0a66c046485392e9d3949e8a786c144eb253f0720a29ced9e95a2c4,
  0x7a962b1adcab8188f2c5e6d3051eff4d0f3b8b5c86b3e07430b10a71f56ef541d0181aa420ef31e6ed8c847bcda64650982b946bad63d5e7359e97e355112b6,
  0xd0779853d0db399a83c0c40deaf30ed14fa8ace559daf581d0ca2a861e707a5a0b1958853c650915f79973424f35b89f83909678f5a3905464d5233491b56303,
  0x152cf2ac132f5436864668a50ca094153bd6a25045ba64a72870d1cb19a3c150721aa198e2769a7e9da80a0ecd818b330
           ]) (by decide +kernel))
          )
          (br 148
           (br 131
            (chk 8 4 2 2 4 16 (p512 [
  0xaa62bfdf633e0656ddf090cf8187fbecc334caf869dea99e85696ef13ccef2326396eed0b78cdac86b0d09668fb54c69aa466af73d3ac56e46ef07baab1d7f27,
  0x2a3f51554cc456a2a76d15491ae7e98da49df0dac8cf30c76d7d192062bc5395eff24df633d861ea5576c345064648d9ea7a325256757acc608af25ddaef063e,
  0x81bed416299a1ea2aa7d4ac0cc776ce42b2a0c0cf9aaa1b090f53ee4648c5bc0c84a2aefa08ed4568a0fd5469b233242e52aed30e6253692524c3868ed1fa88a,
  0x7e9495bcfd9e8f90b367abf037d867c0c7ea92af6185255f9e99b032bc66a7aef31ddb4518e31d67818abaaa8cdd68aa8a7b412be7cac2053bed9ea0c0cef7a8,
  0x5bc7d8edaf94d5559f47033e6225e1b033e68efd20619a336630376a9f574f4b1ade
            ]) (by decide +kernel))
            (br 147
             (br 132
              (chk 7 3 2 1 4 13 (p512 [
  0xa3fc395f67f8745fb352a4d4e50b37d9929d1ca7d2945fb34b75690d3bc79a5cc1294fd7184b99e59c34869f7035087992efb3246694e6196eb32c2a52858b3d,
  0x64bf097619ff677dc34508832b57e2bcb3d959248d5158a062b22ee96c91828aafdde0ef869fa830973061a3955aaf1673be1ac540df74307fbecab2dd3a7699,
  0x3145049aab5ca6ad54a114d29a536ab4b7fa0630c50d
              ]) (by decide +kernel))
              (chk 9 4 2 2 5 17 (p512 [
  0x2a9ea09f5de09f4926291d7c4c523af9e4c58a3af8334ab04b3b4c48cf630d2e3fcab60abc58cc1bd9df197d8a72847d94ee51ca396f6a990d77a5486b35d6bf,
  0x86a0a5ca13c4fa4d4eb6191943486d8d9b1514352d77b3af628c775ed2a146b9304bb6394331c45519536475d5ad4e5768228a88d343254b21caf869eb4322a7,
  0x86dae22ff1fa9a8a5ad657c35357fab2395d63bc2e472a94a1778a5304e50c191a82ef439d74b21a305de9a9d6a32828c8fd528ff6490d50a55da3bd0d29c7aa,
  0x18e54aec5492aad15ab15399a28ea195f0d1de408aac34ef3c8ef518754abb45055d63a9c0adc4d54c586a073d1de15a63a1b632bcbb53b36324c486c6452d5f,
  0xf0375b3ca3a8615ef51725795a95bbb125343d6ee9ada55d9e8c11dccdaca758ef255623da1c7a8ab2ee7a8f29a13d82af7d8b1c8cc1594518a33b9522752ac9,
  0xb2c4cd8c94311a589432cd0e56cb38f75f1665ceff3550d863bd971fd56fb8691130dc6af1594f4565daaeb261a3963221d3d2872344488c654f77839632ac9d,
  0x3277a4c8ca0652d1977aadda48c6ba32f33ad4e48ca361c444c43354f19819fa43478b354b888668c33261a7ac0cf33f8c34669eb714328aa18a1b9472ace7af,
  0x56a38f53beae54d2331e86ed28e40d3daf90347b0c1ca6abeddeaf98e0e53556b79a9afb206589e6394ed778e5a7b5e7a3bd9b1926214681bbceb0ef8c9aef32,
  0x286b0d6caca9650d1c9192357d56d71563f92363a9ca9881d4d
              ]) (by decide +kernel))
             )
             (chk 9 4 2 1 4 19 (p512 [
  0x5a96a7bbc86a32465224354ea7b0e2240cef1ea8c8b69ca8a8d2c68c9feaaa8b5d1d6c30f577d3e2acf058ea2244ad35eaea684e89d5cd0656d54c9a1c35ff09,
  0x1a4350398bfd4e2fc12aaec55ff19524e34c682c715dab9575395d57dfe3fdde2ba539870312aff7e8ff1ca7d9869ec0c7d93a3edaa76bc63214afb207190b77,
  0x8cd8dfebf1198a9e24469e334f13f531435fe718bf26a78c65491ae8ccc4215824a8a31465d9569b81c35da081ae49d769fb0d3e91140c9a962d093aa4a0650e,
  0x4c5158195f51e1a27aa3c34bbd153928eeb7d87da8a9e94798c0d1576a9e12eef2bd4f6bc448894128ea19437ca234b8a84abf42ddde869354357664c544362a,
  0xc869dea7cd5391f2a69db436bc54539ae779fa6194721aff1fea705868eef55e074130e32a791943421a8b7f95d53dde3beb2871ea8ca1ab123286b362ab713d,
  0x73c4eb77829dfe3eebf036bc6450d4f38c26b0d40d163b55d4aa9f574389ac35035390d548a1d9c8c903769d62b30daed1ca1a5c3e6874f778f91ff1921a81d1,
  0x263672a6a695f5dd47aebbca3abed72bac31aea712afd0a78185750e379f6a6d1c9
             ]) (by decide +kernel))
            )
           )
           (br 140
            (br 154
             (chk 8 4 2 1 4 15 (p512 [
  0xce48aa0686bbce366b1c848bb2b54e3b8cd2ec80c558e202a6c55debf10d5390952c9ed3dae35d39406ae0ef573eca76a88aa7a5155786bfcb33bd6227586cf,
  0x71034e89d76a1a29a4ea1a8b3b47fd6ca99466ba9c8a9aebba585288735ca1a9bfe0a40d434e4d73bc319771515d7fa06f138d622aa86aec81a8276a2a9122a5,
  0x543cede415394f6a6a5a9c4250e58c55ab4bb53c349ca9e3b452adebbd3d2eef1de7f8ef3fd46828ff4e4f1769033fcef1fe77a8e2a16677bb562454f350e7ad,
  0x1bd094
             ]) (by decide +kernel))
             (br 152
              (chk 9 5 3 3 4 18 (p512 [
  0xa55c728ef394f231d761de63bb54730e96669079ec9d7f23103799fe40e82a687fd35411e6a0b1e963fce5444c75f8ed6686797f2735cff2cc3ccf17fb1e4743,
  0xcf3bd46a54a8cf3bc435275d89d28b0da3a7b030bb869daeb588e54355b28276941a38ffad83cbfd7653d0341d4f4b1aa81ac58e10763d3c7da065068e9cbbd9,
  0xb31aa305fe278d554d663b4d539682ef519034343ad3650887599562ad46ef2ea5d54b53b065d6aecf2067795622ca19e9554347951bfcb79aa1cb0349ca19e8,
  0x3acf244440dfea7b14ef1414e9535150dd6b949cbb454d41728ff62a9486b567a19f575153956c41e062df033adcb4b15322d8a7694a6a94172cf478977819f6,
  0x98e4f54b3acc71ff571ca7dc1dda14e83d2ce388afc889ca798e581b0c274ed88a82cd21a77a0657cef1e2edc28aac0cf1b79d6614ef1ca3be8f031ea4e9daf1,
  0x69b1c63ad29f33c88d3ca3bbc83a2a7f8ff86a9ca08ff282efa3bec7f8ff34e8e2cebf5b0ef6a8a6c35fe4355d504e5538a1294e5505db3d1f6a6aa677
              ]) (by decide +kernel))
              (br 145
               (br 95
                (chk 6 4 2 1 4 12 (p512 [
  0xe63d142dc9751e2a93927404fba6a0e2a6a5c9cef7285ca3493a12a150d8e0c77fa0e93d5483a12a1212fb4ad048aa9aa3a0e9394149cfb41d117787dd0dcb3d,
  0x1dcc7524eb394fb2a6619f6535d
                ]) (by decide +kernel))
                (br 160
                 (chk 8 5 3 3 5 13 (p512 [
  0x522a75d14fb3b52729eaaa4e2b74556d3458aaa75a8e93ce5decd17283a4e1e683b95155794f3ccd57f83b6aa7ddbd5b1ca76ae48a96eab24ee322a93b55df3d,
  0xa9273fd03508a6b55de29c8aa0e52b1d4749cb322a29eb1c0f06a5bbd622bc29d8eff3bc3fdaa1da874b51a54555daa2a7229e2a29e32f4f50bfe06598b31b49,
  0x8b0eac1116af0de3feb676a9e790c7379fe55a8ddf4b08b7a893a12ed2858e52ceb49c35deb0341cfb77881a74ad6a9490a581a4eef17d66b11fea1a8e41cff3,
  0x16f8a8d581a92ff0af72c1ca9bbc5360e939d641d4356d497fa065169e3b43b542
                 ]) (by decide +kernel))
                 (chk 9 4 2 2 4 19 (p512 [
  0x3c0c66a1a295f66a9daef24ea2b2e1f66ac0d4a4357749107378d53ed9e22ced49ddeb31de56a7259a06434b30ce75bbc86c551651cef718ff274af50a567ab1,
  0x4b93acc59aba4e5f676bbe7acd0ee52cf363966334ad40d0528ec3a287f9ab4512aed10782c9c7dbac6ac0c77987159c8f11fe83a2c459f63c5453acde7f8775,
  0x2b3d080b1cad7fa9e598c753cb3105aa976a3beca3b0e8a49c57a92556ba71b1c2b4af4391a3ecedba96ea5bbe722dcff15d30d1649d073552b0d0ad24539789,
  0x33c9395e69c1c81a72ff1daef1f640cd32bc57bc60e11b032bceb7790d40dfe53cff29ccf30e2a8b0eb3ed9e7986795efb30ced83927434ed7fa847fa0e77b8d,
  0xfa98fb6a986e5a48395e651ca7838f36babca7abe5dcc36b9bca5a2a30cfb3c68a93b3d6622b715241edcb5d434a29397294a49cad6abec2949125ca393bb5de,
  0x73fca7aa66794f33d1aa728a6a9d6c31854e60e53daefb81907127579776bbec05de3cf72757a9e67bb4939d681b0dca314a7a9c6ba0efb30c6aa9b0d0bb578c,
  0xeba4bb4c3a5863bfcef292a99437f9d652d1577bb47fbec7fb543fd8e3fe06a713a72b0d47390a183ee86afbba978f939162b483b47272ba93bae8a3fe2a18b0,
  0xbb31d035395b6195b41ceb3cd4730e9677d143ed5e679d635d27819fe149aabb55d38d03639073ad033fc3fcce6ab1d2a1aafb1f6ed2756640c77907586a6414,
  0xff3ac759fe64d3475b94b314daea921dac77f9ae75d2c3da0e7f8
                 ]) (by decide +kernel))
                )
               )
               (chk 9 5 2 2 5 19 (p512 [
  0xf1867d8a12c4c3a2c34a6b1e0a2551517954e9a9f2c6913bdda05291b63a6bec14952c269a75c0d0d3b67a58ced31d059c8af8b32bed6a7d1539206c33b622cd,
  0xb4849daefa087294eeb38c3060a7fd0cef888b194e48a13433bd0763afc75a065cdf65344164481a1a5f84151f3ea752cfba191528b03524ef28afba08a194ef,
  0xa7a993e8485192e9f7d9c61e5d6524eb728a128e2b54e4a9431f76f51e0b0da29de0969f5ec305f671d1c4f8ef5f0fb51e0ae51f6a39daef9e85bbad071f683b,
  0x468a35cd8d18745868a7638ff3ccc321b433bd492ba53cd53adde3b69341a5827dff471aea39ff5f0eb29cfb2360a6ac0c81a1a76d24a0832becbe71bbe7ab10,
  0x9013b55e23dd6838a781945504b313a76a92f32beeba590314eb738c759aea09075361a2de07052bea39caed9e87290681c154b41d9ec31f63ecc34ea8a294ff,
  0xfd34f384829cab56982e5454b938c5ae0ed5286839d6426070514eff22a6a9c6efa08712b45f69a56a5441caba0a1a3ce8ee528ea6852892f352df6ef76cf486,
  0xfc7695aa38d53b5f60d4a6bed4275bbe834b1de435fe828ff1fea1a3872bccffaf9031ae57d1ca38cf3ed4786a070512a3ba8e4350581abeff53820b033bd157,
  0x453b1c3949f2cdd67987fa22eb3cd6e555473cc79a9aef7d8eb3cd6b1d6ed031ed37756d6b8696679d3686a48574fb305e62b60ee554c79d248391eeb292aeb,
  0x214b713e53976be96f6986d347d852972ed0857da0e9d15e7d95660a35cb3915e5d956a387da0ea9a7454ebe578ffa1c350353d14a3a0e2ddd62754d3eca781d,
  0x1033ac84b14af1fe62bec3ad4e7d8a9d84ed
               ]) (by decide +kernel))
              )
             )
            )
            (br 152
             (br 136
              (chk 8 3 2 2 4 17 (p512 [
  0x56ed22ca73fd4c83b558e41da72310d3bc53986e51de83b0463b0e64b8c72a0e7fb4c86d0e4e1073d94e719d68090769c9cfd91afca39da668c1d1dd640dfafb,
  0xe4c36b94f30d9e53c30dca9e9ece3648529524dbbc5f172d746876c1c33e0683c354e0ed3dbbc4ab0ce33ccd5558438ed4a99a7b0ed22ddea3a9e6ba5c559ca1,
  0x41dca51a1a8a8ef4d4a6d0ceb30e9631cf328d4b10e75a069f3fda666c9c3969e60c5c98a7b1caf3778c353c4ca9eef5b87b2
              ]) (by decide +kernel))
              (chk 9 6 3 3 4 18 (p512 [
  0x2a8e83b0e470d0ed43479cd4338f33b5de3ce0f6326aa19e6e5079a65de86bfc7e8ff6483bcbf7fd06862fcc771b0426b6b809ae719d6838f372a1a76b4e4f15,
  0xcf56cab927569aea7a9945173035f4324e5a2a6b571ca2adaf4d0ff3eceb939e3433c845bfc938ff31e8a72a868d08b7f98e6b9ed762b43d64e75aecd758bb47,
  0x195a29f70713b2711aff7e85f9aa67a872731cff8087dc9d031fe71977234e3788ffae9f679648ff095819fe796b8bf3ec819aa759faff35d76a72c2ab8b3a7a,
  0x4c17faec2dd76b897f8198e7590377a2c58c4f561778fe793f4d6afe4e1353cc9c7ed1cffa8828ccd3cbbccf24ebf1d63cbfe8a3f5453fd275dbec5492a819e2,
  0xb632962874b7fac23ed039aa74a59f64a8fb38e8a52d67aeb045fb1ae56483ec634d206758ff3aeae3ad4e52df7356985199eff35d01192aba03032bef12061e,
  0xd52cfb2ae15659a967b55dae52e8e35cfb3ad4f35788fb55cef30aa19432874d7dbfca89473fcf251cf152d57305d671cd57e1c681bfc81cd47a87da07696366,
  0x648bb78a9bf5c62fca3093d55faa298a2dd2772840d01aabf4e53fdbce3a087ec0539538aaa34b12be7fce5dac70515f4ef9a93553543135b9a8656cf5fe3ad3,
  0x9a24f4f3bd3a6a88b2e6b733c81bec5b8bf2ddab417e94f3eca79f753515ea1665bb4df233cb92fddae50f64c9621ca7cbf54d2670620d013c4f9202729fc80a,
  0x18d4978972274b913a589736f5255f0b7355e2f93f8ed3f4f113a76d24d567acc3c5418187fb24f393879d55473c68a2ce7227493a826acf54d4e6027cbbc9ca,
  0x1e429e5bd1d5ab199e61a72fd152a498a1faad2c4538db6f3f9492a59e9d0cf2ddfab914b669aa25d5734dfa175568f34f81be41e503
              ]) (by decide +kernel))
             )
             (br 145
              (br 156
               (chk 8 4 2 1 5 16 (p512 [
  0x50fb9e90172d743eeceba9459ebb5de15e779170141ced63c443ad9e11af95e5357f8cf1f2ff7a8ff264b3d6d470cdaad0ca5bb53d778505feeb34cc755dc715,
  0x92cf598a517249d5e9515efb06f5783dcf5da3d682fd3e45bd0f0172858a02fd0cdd260aed10580a926299a76a9d8f0714ba6bbc839f61e33d41d9e3ad07728d,
  0xf2f50ff93a8e26a6bc9cff7d8eb3fcc7538af3ad870114ee31865b87a93a41cf4ad2e59e1eacf8082bd2a58682fd404fb7c8f92822de06fd13a5cc0461a02406,
  0x72abcb089ec0d9e93d1cff0b3b0654cd557e8f4919e2e5fe3fd1649cff538d530d6f3d8189ea6b27549
               ]) (by decide +kernel))
               (br 154
                (chk 9 3 2 2 4 19 (p512 [
  0x315d93a1261c05d642484bfdf6cf03fcf4a6a8b5b9390376a960c5ae9b4808de459ae206971bcd722de65669b3d434809d67289ed2c63bcceb39533433b62aef,
  0x15358584bfe1a1cb3d55d4d12a76c35278ab5c7a8abab30d3d486cf64e5246ba026a8abac4d58492754515425db0d22a869aa58aa5fe49cc322a2b4bb93d9d4,
  0x2eec6fb1867d971a6aaeeb1ea808fb34ce33ae1a58d578aaa453509355f6e5058d9e1ac75fc9c49d4f81853ec3037da0249d533fc21cff4ea9b01849552bd571,
  0x3ede6718769427d956297093ed5e2049520a6ad34fd53c34435323eca153aa5fe5cd6140ca0a1253a96455e653e070138d8e534bb2ee5890ea5c2456976a70a7,
  0x9153f5095db1c2aa50a14bb86863a64b9156c54146aa7aa52a62b0121a54456d15d678bec5154e5d9621ed5b2acc0b0cb1163afa8afd5361a534ab8493d21cf5,
  0xf12fe34e9a5fa8615aa354c91ab86d255da64d6f3aced40ca93b857afc3b4c5a699a7e9aabb1f219ab4ab53c348194b40e1a8a8bb3adc73d20640cfdaa
                ]) (by decide +kernel))
                (br 160
                 (chk 9 4 2 2 4 15 (p512 [
  0x549714f5bd567fd3433454b56c6acd86073d2027285896ca3aa8f9c08af0f221947019383feb767614f9202c69caa5a585b92e579ca697582bdbcd776d0e2aef,
  0xc4aeb4b798a929eb195eba99aa32c675afc3fc26d8ecf4ba6c0425e4e55b125d6963ccb72a4d70afb1c069a14633937631527f98327b088b31480d35d60deab3,
  0x4e0c6a1bfcf10ff5298a7295f018a8ed0af76a74ff31431d0372c044ebee12d70d53964e1daa6c0cf92c67aa06aa95566aba3355dad84695e4bb342bd5b574f2,
  0xa190335417e5793b5572c9cff7d9011da40ce5a6c1caec9e922b5c7090a18a15d8cdaa8f9528bb29d47157f9faa3a0617f011757ea9aa2a06a128ac53b60ec72,
  0x875a9c7aadd760f5a9d8d6faa85f96e50c06ae7e8eb306861b49512a7ca9c589565c96f3d81a4f151033e4c508728dca9d15affaa8579aa5fb9441dcb273fe02,
  0xf52e4d512e54972a594b93b94f924e548fd57acc9ea96a7
                 ]) (by decide +kernel))
                 (br 158
                  (chk 9 4 3 2 6 23 (p512 [
  0x8cab2662a52c2de0686a2dab11ae8356c6ad98b271034593a669f3450ad3c44bd6c66d1e4f431ff4d033e8f45b09e7117d8a5aba63514a787b54ebaa2c45daef,
  0x24f11718a97178c46965c4a1a2315a28569154cc064e3c5271f3556045664e52d17431164ca96404af3043c5012fe8ebba2ec2404ab56493a5de7150f6489c63,
  0xa7a0f4b2baafa9eff81861d8440ced3d987072befb1f62bd0333e1ab13ce4e1e74f33e22207013c4818f940dfea7172c38ab5c3cd164051154cb181840687155,
  0xa4e839eb011ea3555d53e02356227fc56062beff18727206a3c14a39921b8f58094a52e0b071ab4da490d41c911aaa1a4f1572b3c53cff82867a030721b5d19e,
  0x8eb41c245077d8868a9a675ddcad9d74b3ce4ee5176222eb3fd07a29073b42c54e7698683d9cb3938953fe2a10d7fa9ebb3ed07444a70d583a44c18fb88ab4a5,
  0xa619f6a387690120ced829ea1ddaa2b4833252a2ab5958d9e4e2bea1bac619f70749e8a3fe2a1fb5d3ec234d5aea9ea1c5461c1df2bf1a652cfa769f6404b781,
  0x8ca98eb654d350c53aaebb0d41ca1c04fb7fbe42a4d5838adc9d03574649da56c1cb1d35fea3abe20683d854d51e0a53c7da06599e6529eb273ad0580d24a5ab,
  0x4775adc2bb5f868c311160cfe37a8f4f15a88a021fd013d4fda7a9c434c361edeb7838b1aaaae8edb9c35157fc0c6994f8182534d05a2901a58a920d4317669b,
  0x34c53d2c34ec6a5bf4df0714e83a8641a961aa5cd54ee554a6aeece2454d20dfa3555d15f4380bfd1514550c43a2b017fbac379fe5d943454fdae98657caebfd,
  0xb32ac59aceb1ab65dade18ac32ac5b610bb3bac457d2e3b493927afa9d0e116fb5fced1f627027b1b0d4721d5e
                  ]) (by decide +kernel))
                  (chk 7 4 3 2 3 17 (p512 [
  0xa9c1d7f3aef2bfa4ab61ff0552e870d455da2a67897f33e06579c620e0f0d6194310d5fc44cd455de554bb50c61ec242d6457a8656976cd1234728ed1afdf745,
  0xb9762ecaed659e3bd513d57f490bf33dd67f9ea2a707a79032067f8eb56ca5ab6f120aacd44a8ab6a5d26f30d29678a0aaea2af553864c14373aba235182a960,
  0x5f9fe5654f3b5de7d9eb4d15a7a86e728ac9c75b51d511d6779f6cdaa8edc
                  ]) (by decide +kernel))
                 )
                )
               )
              )
              (br 138
               (chk 7 4 2 1 4 15 (p512 [
  0xc5c6823fe1a52d3d9a9532fc5fae44f573073bd0d325ca4050d2033520e9aa1b3d69bac50dfeacaa650c4c99b554457e788f3638a1d361a282ff30c77bce6ae3,
  0xb4c1a294d0af424aba090da6bbe7aff20217cc1296ed42432a85de101425df3d9a9ca15335649e2f32a64f5533b54750480cd5fe6b94f053abe0ee527b3579b4,
  0x1113c54128e8087aaaabf52ccd3c5de304aaa8eef4369a29d0d3
               ]) (by decide +kernel))
               (br 160
                (chk 7 4 2 1 3 14 (p512 [
  0xec720281bfc81bb47994a354ff2cdf660cd47f9e6e31ca6298e718bf14a7698a575933d2af357f8ffa9889404c514a76a9aa127ae355bbc2c272b0cff9e98b05,
  0xb09562bcd527e0ee54047da06729aa5360f4920
                ]) (by decide +kernel))
                (br 132
                 (chk 7 4 2 1 4 14 (p512 [
  0x2142e5649012be18666d34afc3556fb2bf0317ee333e6a07fb2c358552466a9427df73540dfe0648fa7ba6bfc7da6ae51feed69cf422503619fe1ff3d3f66b05,
  0x4afb38d46c9086d3511405fe799013ccfbac82b61aff3cd49167011f74fa5b4c77827daa7fd6c4fa5df63ec4354938e9a88d9cc169afc1db11a6d0c4795677a9,
  0x57a9a56c34d5151a6bfc7d94f57cfb1f74b439033ed2a1
                 ]) (by decide +kernel))
                 (br 136
                  (chk 8 5 2 2 4 19 (p512 [
  0xd769df450e58395d50c72a0a51b4e02325056290166ce43fe0a3cd8a1d69d53d4e20a6d275862fccf40c1c6bf274d375a0619eebb5a9c67982819ae71b0e1b35,
  0xf1a7c1c436d664a02c553820ccf829e22fd730d15d5ba03033cc819e65fc1c83b8d862fc414a38197ea589f3957f2a7515bece1a64799eebad8f113a56c0e870,
  0x113a72ab4f30792761acd316d620b013154338e9e1d646b94d53f4699e681dac82d0c79d3c7fa062fd9a2b56e7190552c2b6a269bc469d7ed70d1fe699e6818,
  0x414829e3611e2ad046b04af829e27e9cabf186e32965654b3fd7e78bbc1ee0a2c2ff40d2a2fd5a1ca7fbacc71cb03809e62546498e5d9c4414ab4e90d6494b
                  ]) (by decide +kernel))
                  (chk 9 6 3 3 5 16 (p512 [
  0xc9df57768f127ab79deed29c76ae62e5e229c995fbad9e1ec550a6d549f598aa93eb3536eeaf2de546b24f9519e90567c0c7689f4060aeb12e75886bf38d8735,
  0x7e19aef9ea0a6b9ff477d84b966fb54c7dbfc9e9fec11fee310556cfb7fbad4e4f425df6a994775a0751206a9b32c0d25591734f60617e2ab674f692ff75903a,
  0x7d94958a97479e94d3ed0329a2dcbf4f4f1759f745167a4a8a526a6ff1f675955576b21e3699ed1e86ed09f78a0a1e29f758ad8d33ad5b2ecadd269aff25cb31,
  0xd4ba4a8a526a74353bfc759f63eeb6aa8a6aed557fa8e2b67dc1d5729b47ac8a5a069f324add1de241e922a295132142c333cff0d727d62175435fa88fbacc14,
  0x69a5aca4d0ca4b068e3ec66a7b4754c9e82cea9bad43a2c154bb585dd3547525f75108297e3cd15d7014c95b3ec71c050352438ec65ad6333d4681cf4a68cd59,
  0xa5643ad336b3ee8613ea73ee0e17eeb1cb591e2419f74315954eab071ca64a0f4d0af41c83d7df62317ea6a0eb916211a9b0361d148084fd8cbb5140f7639ed2,
  0xeeef5914b2b69f4054e30e066994b11e93325597dd7c3c4fb35c58c0d4f471f640d7352cfba3881a9cfb2b6a5a07a1ac8788bf4cbaeae1dcbf0f54cc0ca3bee9,
  0x177103539a7610c3729763acfbbbd440c553baf1a839f629d073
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

set_option maxHeartbeats 0 in
private theorem main_closed_0 : ClosedState 218 (rootR_0, rootB_0) :=
  (br 155
   (br 142
    (br 121
     (chk 7 3 2 2 4 19 (p512 [
  0x5989237aa272108d4649f09d3fa844b8ef23c9f558e53153550c264e1430747dd64ad07699273be664ccd388cf4b1a9634d831aa7298b5b4a53d84a2663dd72f,
  0x85314b184a85233e5de8f931888c512e4fa47275153983b351322693a3eeb2320ff093f4cd1e294c4e9f4b24e919a634e0e27ce33be223b5295969234d115c96,
  0x3b4fd0a1c0c2469c1c3050963d9c42c8913a4d4
     ]) (by decide +kernel))
     (br 117
      (chk 9 3 2 2 4 16 (p512 [
  0x34b884d4cb11a684c854b4155e44d6b1666f19290942ef4986725c51e7a82962b5abc33552bf6190933ea3acc9e95376932e516684c84a912e2853154b0e5f07,
  0x830d9384eddea398c8699a7ca0a8f8d89cc1626930d31132133513283053f9530e5206a6a75f8ee778bf2b67193d363bce31de5486f05d549099a5f9db2917f1,
  0xb72ae9ca9d6b19f337cc4c6193d4ce46485332671b5f896d253325f39506262fdc633cd59386796ea130442a745b99e4ce470d24eb38cc14848678efa6b56699,
  0x5474cecebf1e25168672a126ac8490a4e91a8ca694e6a8ef46eaf3d86884a6d4b14db3afc7ccbc7c9ca4cddebdcf63e3bca286a9c5ca868efa6c2632cf2aa1bc,
  0x4b329c72a5a50be63e46e4ec31ca335f293a3e152ef0c37299abf37878a130d3e45f9df9711584a82632127caae97d556f231492ae97cae123bd270c6729da59,
  0x97c248a9da9993d136bf4bf022132f318adbbd1f1b2b6998fe8dc9c51e1a39
      ]) (by decide +kernel))
      c0_sub_0
     )
    )
    (br 154
     (br 121
      (chk 8 4 2 2 5 16 (p512 [
  0x7dbc84a5a48d428c91f4f4bd8e3f63e7f9d7131f631d27629ca3ed9a3bd4f49cff1aea72b89712d3edde8cd2d2123ecd1fa6992e66cf53e44ce53354b40d8711,
  0x50930f26172ff9d9c640c4269aaeaca76da4b9206c3a586998225cc731543093ace3978ab8d547cd750c0c4f9ca6ab4c7fbae7b1905b3fa966282da96354f94,
  0x4e35d87211f621ccd5052d354505dea129a6b9f749129779aec5938ef35e422ff8564c4b94a5998a60a7c62b0c49d0377c867a3bc53b1dc709206ae986849ca5,
  0x3b4628c53954ef94a4778cd254f52b5da2865cbd51fa09416b8639ae4bbd5
      ]) (by decide +kernel))
      c0_sub_1
     )
     (br 150
      c0_sub_2
      c0_sub_3
     )
    )
   )
   (br 151
    (br 150
     (br 113
      (chk 9 3 2 2 4 16 (p512 [
  0x7d6b45b1c47d4f829fe85be69227cef2374718a7a99ac720282a3659e268b49e6a31482d24f590d044ceaa49e2a608a9354438ee4fabe6a27ceb3d51d3ce42c3,
  0x7957a796718e2f16e4558e31e6b3353e26858829f33331e3f6b21658d1f42d521015a54a6ac550547df20c77a8ff3cd279ec55051ea79c4eba4050b2d2b59012,
  0x364e47fd1cc73cc3cd1b7a9aa829ff4f458c120a3d5055296959cfac715e63c7c31e3f6f112454493554a868fab799853cffa3a2c435428f9e33356be42fd0e3,
  0x20b1f44ece44c8aa26f5246ef14a5263689c04f3638f348c3be4679b1d6717f133b85bf1631cef43c8c9f3ce8e48c8fc1513444eb20a56a1a4ec056f332c669a,
  0xbd501142649577f9e63fdeaef0f582a23211e6246c7486ae4551369880d263650ca9a86b7d1d5729e759df2331c8abcca49233cd8e9a95313aea2c48e1a9a8ef,
  0x89
      ]) (by decide +kernel))
      c0_sub_4
     )
     (br 125
      c0_sub_5
      c0_sub_6
     )
    )
    (br 143
     (br 150
      c0_sub_7
      c0_sub_8
     )
     (br 150
      c0_sub_9
      c0_sub_10
     )
    )
   )
  )

private theorem solve_goal : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro r hr108_hyp hr112_hyp hmid_hyp hr101_hyp hor h3 h15
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  obtain ⟨hc0_b135, hc0_b139, hc0_b146⟩ := hor
  apply main_closed_0 c hn
  · intro x hx hbx
    rcases init_r_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr112 | xr101 | xr217
    · dsimp only at xr108; subst xr108; exact hr108_hyp
    · dsimp only at xr112; subst xr112; exact hr112_hyp
    · dsimp only at xr101; subst xr101; exact hr101_hyp
    · dsimp only at xr217; subst xr217; simp [c]
  · intro x hx hbx
    rcases init_b_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb135 | xb139 | xb146
    · dsimp only at hlo hhi; simp only [c, show x < 217 by omega, dite_true]; exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at xb135; subst xb135; exact hc0_b135
    · dsimp only at xb139; subst xb139; exact hc0_b139
    · dsimp only at xb146; subst xb146; exact hc0_b146

end OMA.W315_112_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := OMA.W315_112_H1_R1_H4.solve_goal
