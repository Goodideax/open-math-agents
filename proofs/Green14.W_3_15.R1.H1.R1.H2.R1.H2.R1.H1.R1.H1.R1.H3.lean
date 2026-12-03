import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_112_H1_R1_H3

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


private def rootR_0 : Nat := 0x2000000000000000000008000011020000000000000000000000000
private def rootB_0 : Nat := 0xe000000000000000000000000000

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

private lemma init_r_0 : ∀ x : Fin 218, Bit rootR_0 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val = 101 ∨ x.val = 135 ∨ x.val = 217 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_0 : ∀ x : Fin 218, Bit rootB_0 x.val → (108 < x.val ∧ x.val < 112) := by
  dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem c0_sub_0 : ClosedState 218 (0x2000000000000000080008000011020000008000000000000000000, 0x4002000000e000000000000000000000000000) :=
  (br 125
   (chk 8 4 2 1 5 14 (p512 [
  0x3bd4f7030f398a8669e22395178c8cd2bc7a9aa66d3488a3290a75e24645d24262bc4b4919b6e2c6aab57250cc313e61c9d1740e1a4c5110c33ce975151e6f35,
  0xc90cdcf1232d57a88b1dd1719eb3a2e47b0e1b4309f51ccf86ccc78a6e39879306624dd29728bb60cc3a68e53048395b292d6acc861a45841d86608ee56c349,
  0xaa2550212d3b9ba94cd24e3face949192792713d4b4648ca7e1a33d313049d252aac3475a62e59087aa1b594462ec30ad2a4a5202b92628cb5490cddca485313,
  0x2aa6a9e5292ec90a12485ea2429fa6d642349972d1c83a
   ]) (by decide +kernel))
   (chk 9 4 2 2 4 17 (p512 [
  0x107aa9d433ad09456ba99a94729d67a89d4d95a8e941424c39bcd45d95d4cd4a4dcad4766a9f7987a88d27502575359b9358ebcc50ca0bd4c5336bb0b4062f19,
  0x361250c4f31daf371862c6b7a2b3383a6a67a16133678f661b5dea11743212c37585553a56b9475cd602282539dc409928ea928b14e6ab1c7288d30e8e64a2b2,
  0x7a9031ba5291c35862df49404a4c3613071151eac342c8ad05792830721a83af2a718639c5e0630d9e5044f1ddd65047930d1d2da8ea6b17252bca3b077994d4,
  0x1f23d511436663d4ada09ec7c8e53d682b729a3e666a5919311ca3d5aa51e63414a53313381a8315475e6254a922a7acc5490f112b55526067594729e4721133,
  0xa9d30cafa18a9a48792354148c8ed2572f3017d1c7f8186f2fcf9998a750453a82504da504a750c0ca4a0640d0d7a9f3333d88b292869f3334f8579e4a0a2c9b,
  0xa3d4b995a33d0b69dead50f54c97653a670d0e649d3e1cd3326d6e5ae178b28e99ad2678b71edea85bc687031862b444b0d7284bac4794a25479638ad3046095,
  0x19217886d6388f2548b55479316c7989aa5244c7166aa9a798084ab0cbb1327724218aa727cf2274a929d1ef515d3d4f12ecba3552aad246b99337896e80a6e1,
  0x177a9cad52e5293c499a466393330d23a192318e88db45cd360230cad3d44d97615af13d69aa5c8d3b869151ea485e27c98f434ec31d4e3c68261c8e62d723a9,
  0x1
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_1 : ClosedState 218 (0x2000000000000000080008000011020000040000000000000000000, 0x4000000000e000000008000000000000000000) :=
  (br 142
   (chk 8 3 2 2 5 17 (p512 [
  0xb8190365c9b3d5523ade68f16229cd328458a2c8f7996e14ef581b1c7aa0e30dc634c81234c91ea71a3e0a234c566879b4d0958a7c103194c5e682a06205eb17,
  0xc92311653b4deab707b1951926c7786a6a5755134c8d1ca3b885ead721a7287b21a5498c79a6a849dc53ca4ba3cd9a1527758abc5c8e33b8f5415ca14f31304e,
  0x425d69b11a2b5e2798789e67d1e743818f53cc789e6c3548d3a48f12a50d3d4c934e6a1e6c3415caa71ca698eb424c3838759a703898e58
   ]) (by decide +kernel))
   (br 154
    (chk 8 3 2 2 5 19 (p512 [
  0x646509416d23ed1ba68c72bc579aec33ce463d583331e28990d818b7c35ae49ca7194d77a889a9ceb26caf3c89f1cc54a0657c345395e8bbd4579fc58a2df6cf,
  0xfe3d9365ca9442a7cf215ae364c047f8b92a43dac53e3c4c9354a12b54e13eff35ca74590113e64916ad465d643498d4501a68c529c4f94f471fe6ac054afb0f,
  0x4ea48a948dea1175d5ae32f10c78ca124264631ca798a845bca17f9514156f78b5c788619525cbc5173fe623fd821fea730cf191c346a8ff38c93abca1354b91,
  0x1050ba82bd51318e8b0f598a2282a9c6394f191e717048a949b9c691b0d4d539193d47349d5e4656245c8f2bd727911338de64653e57b244f932459
    ]) (by decide +kernel))
    (br 77
     (chk 7 3 2 2 4 16 (p512 [
  0xe8596e11aa72dc8b425fe434a180b1c5ba46608539867934c8d98a0220ec31dc3da9c58a3489a53338694d435110c68b30ca6a9e0b0321a1f4c3255e2799d6cd,
  0x9b3312a89a9de2848a7425fe28e61a672346e0a41479808d394c345492a588f246864a2ca1952a7828cf1e2699c67f8c546a9e1a414458fef53cd86436132114,
  0x11931b05534eb2724e5ea94a2256aa44c4f2698c338d07113a4a
     ]) (by decide +kernel))
     (br 99
      (chk 7 2 1 1 5 11 (p512 [
  0xa14c2251a29bfd4e5b9dc1f5ea71919425e629c539e64cb4cc68f1ea99a1a4c9011ca82c24a73d4f24c454a46a7469ec53a846ba26235e650853a34a17fa028b,
  0x8394a719f47195e539827111a3ca246691
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 19 (p512 [
  0x7b0caec5e3252cff16e99a14b114e61a2e1fe7da2ca730cf73115a7d96257b3c1dc61c64ad7db04618f64595f07948578af7298ac915e8118291bfca6c06130d,
  0xc934d16b729a9194b648538e25d46b0c22cc35b87922cd33ed3e27cff3ed5eb1908ff1a634d1e57bec1cce342a960f33153467a8686a7060dbeab33262609ea6,
  0xc320641cae9dde2594c5265fe7aadc7f88f469ea0ea9f2dcf2b1988cf324a590ac1314609a6718c9569525ca7ca5a867dabc93aaea19a635e463fd2350d32206,
  0x1163d86e3b8c35662631a1445a074b1e281ac6463ed0722e81a2775206a59938d608693347a9ca429a648d07628c960a9c4faa44fae47888b4692ba58e341c86,
  0xa525269a5260a66901465ab090505438ca2282b96ba28252ca9686436d2428cd748ccc5eb1718653b5a334b1aa91e2de263ee3635e2ea596955cb4ae75d11777,
  0x14e6578cf1dd16d7908d530c7a942a92767fa7c95a0e3fda63d58662dc7212aa34d1333eba71a9b039c883d05ca107a094f2b8088399ac54062305232899199b,
  0x86428ca6994af51eae5065788f2b15bc84909218ca02cd1422e53e3fd2a7a889bacc15360613e7934cae94f8d1eaa18f5a59c6c50fa62a0e950b76195e45ae43,
  0xd31a6c13142b5a6428f231a79588d35291a9f1524a867a9d074f9161e5aec313e3c8fb30d2aaf7a869bd45697257d043d5e6c317252839538a74595efb729190,
  0x16250d2b190f30195bd42148d52ede9ba02b689f2b4af11e5ba2cb6aba93b0c5b9e656a6e6aa9e3230c95576225742bc7723ebaf34465222ca73ee9ae51418c8,
  0x1e31940d0118d575235566234d6555461962790f28d
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_2 : ClosedState 218 (0x2000000000000000080008000011020000000000000000000000000, 0x4000000000e000000048000000000000000000) :=
  (br 82
   (br 102
    (chk 7 3 2 2 4 13 (p512 [
  0x93c8a745cff49ceb50c1440d3e4d8b6a7315202719430553883be4f39987929caf8ba342c54246850bfcf35788bc16363fd0584a3ca388f6a9092be6e23e36fb,
  0x851cc1cc81448f6af46c494ff9ac242562aaea4a13eeb3fe5624af33ae2e405f24655522af33e4eb9a9e483a26554c5808eb9288531462ad28
    ]) (by decide +kernel))
    (br 71
     (chk 7 3 2 1 4 15 (p512 [
  0x7051162123ed358254854a2e5d57b24928d51f4b1ae8809eae540cb11f69afb1726096222a72aa4fa1ecf32154e1ea6d284d57d90545482a54a89ca8cd762e8d,
  0x48a9ae8c12e4fa2dca90e63956e54d34144655b9f49592b378fab92e89badcd731c63972b69f626d30e340525a69030fa53c4c58b8cde0c293bd43eae475c95a,
  0x24f151729388cae49949c93975138a9b4d5394929d68
     ]) (by decide +kernel))
     (br 146
      (chk 7 3 2 1 4 12 (p512 [
  0x5b8cb94f8e38bbac3b8ccb548162d2938d5e18b5f1f46a9029bc8456a2b17539361e43e95ab915a40973271dd3ef315d8b9520a69f35d722b6521cc9f2be6efb,
  0x8ba57051e4ad20a699721a70546421a6a791aea192a5da690552438d4982d74c93e9191c6c956bd4678d333d524a9212a4a695a771ed5e34c9
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 20 (p512 [
  0xa116f55892112262a9a58b5472ca46081cc85eaa6cdd4e5d8ad99e8dc84e54a55e4e5474dd3319e4f98f485fe5cd318d89f5c89f2be6ead28698a6680d366afb,
  0x5682534ae95a4599e5bbd42154e5db54284698f67daec55320f5aeb1ccf1a6b71a6c5879bb91593a7c465ca808ad7aa9c3d5013cd5b358bcc47a92229ac13c98,
  0x909153963240e2222cd310b3731cd57a8e544d357ca9eba5355d4a51912a2be79588e56096ef514d809fe575ead50797ab1427d03394f94055b3504f2deea6ac,
  0xd0d09ae8f345d093d47a9e6759926289f39542ad0a77f9ea84d366b1917638f1a1fe80c5535b688abfcf3484629cb190ee7198e3c9aaf526a729aa94be46b9c6,
  0xb8aa72175499accc6aa3709a68a6a6a5d56c0450533aa8f5395ae3ccaa8e5cebd5175687fc84f552509a684b1ea3d5ca3ce436f1e6eb1777ac5c62a167a9d67f,
  0x6c8c569e68b105a49ea7715a2ec6f3ea867b5387fa5256be43dc0c54b3caeb1d364547f98ea3a668aa1294d74ad5bc4c35d0b236828aa729a8a929254c153917,
  0x4cb59a684c1cd75b8b120e7d29a9aab4574ad3e9aef520e7ab143e54d7a9c683d242ab0738cfaa18f51558a7753cdc3d4379053bd758e5688d2b484bccc79ea5,
  0x12829d6729f233b413248d5b43e8f35051b212dc959f290c14a6993357ad0c3d59e638819bc5b1dc9dc5d094f917424718a150d328498e8ba0e731c6a19dd5e3,
  0x2cb354551b7a87ac5c82abc455eaa4942a722a9ab1dc72b2da8aa524443cc0cf99982e69a569aaf50e382a2a6295eeb1aa94be68216f90d053938d29a4a13072,
  0x15d5b435cd318eb79167d326bb054d48dd34415fe3fd39123adaca2dca76a98f21
      ]) (by decide +kernel))
     )
    )
   )
   (br 102
    (chk 9 5 3 3 5 17 (p512 [
  0x6a3b694647da860e0f250c35133cd2529b0191c2418aeb8292b142548c52a67288c16023ae268c8255e2e33fcafc4e6a8691340445d374f98ee3988c345df71b,
  0xbc4558a9ba6292aba3e501959e47cabca6bfc3fe5690c656f63232809f64d4fb35256b146295b490f3b4a82a6a55f22849abfd2b44d05404f913790bed12292a,
  0x55cf6a71334ae0e71883abcc531ca73ca6cee0b1719e7251153ad62629e47988a8f72543532af16257b0c4c5c61ec897f8a980a9d1e1e27c8cb0740503132479,
  0xdfe41df23fd073e5122349b80abc7f8f64883db1d623e51a618a1072ff1fcf955d3e79539331e4868651ee4a11e82226863e50199abc469623e53e838b12648d,
  0x69f31d360fe7fafd271217998695c1c5f87f4ce0e7b2aa496b29f20e4a5119298a8688d80847a1d9c8aa0e619f3375785b12a732aa9aa9aff21b011c612b1548,
  0x9a667745ca1cddf61ff0d41c50c943e6024ce0e8d0f62a4f995a2441d673fa543cd0731a569b91abc839274464a2a5861bc5b9987187b4297ea130cf220e3f98,
  0xf27fc8c4a9f3070c34a8eefb53e1c3d9322a49f21b0112a4f8a927dfe52602897183cc551d1e28a9ede6296f34ed2b4060e7c88aa0ef343479be666534f91357,
  0x8bafd422568c96b83a7c0b68391d3e9b11e639dc4f9fc8ca1aff58883a448918e869e2991d683a669b13eff5b90110d7893e2f987031f2a6bfc4c9424a9ec4a9,
  0x576d6435367cac4759f23ad17488f13ad3243501465fe31512b70a12253e3ecc338cff538fb3acff26d7e43563350718d43f3b9320be9f112c70eb3fd3e3d902,
  0x15d17354c31f2828f92453261a9c8ba1a22a9a4671e50d335f90361a169f2622630d
    ]) (by decide +kernel))
    (br 86
     (br 154
      (chk 8 3 2 2 5 14 (p512 [
  0xf8d87f27caf9bb242bcbf17e7f1cd3217e7f3a8af35cf634c8b4f88b27c86be486bfd62a110db4972888b94464225479cdd1b43592434ff5088b34ca13fe269b,
  0x9e6aafdf63fceb34c869a6fb58d547f90d4952a2e64223686bed9e22daa1d67d9fe9f2ec910de69a9d6319116405694f8a7379e61ea3ed7e60dac45c4e1a2bc9,
  0xd98afc51d3350e1a5ca221bd8afb091a62d319454afd32242d31fe54afd3e1f6f558d045393e4a87f9ea991fe759f29f5f99e1ff2121a6a9a69521a328e65c9,
  0xd7434435fe759
      ]) (by decide +kernel))
      (br 114
       (chk 7 3 2 2 4 15 (p512 [
  0x77d94d808cf2dc9f81c345b8f32fd3eb92428b99e1751a888771cc6f5787f1dc6f214a15b837a22952fd3f370eb22d6e5bca94cd3f1b0ac8d25d4451a40d6f29,
  0x48c458ba53a228d06334ca9458ee50adc5f95e3b9529f1073ed2a8997e2e9554c4a15b9fc7ca067d8ba5b89e899bc465a661c6946a2627c174f683d654
       ]) (by decide +kernel))
       (br 146
        (chk 8 4 2 2 4 14 (p512 [
  0x89ed0b33d361f678a655e354b938c99bc53e50547174c97991138d4d3545d20e84a6f2b75a54798fb4c8fb4a4a15066234c64bd5822bcbb67864bcdd650e0317,
  0xcd349d3e22479dec799dd523c543434d555d32132aba2cabaa4ba58d431a6a1adc45933115f8d33cc719bcb74d88b1ea7d9bc78add63210f51ea789eccf5387,
  0x113649ec9f09f45cc4b58bf4fbec38d7f01132cf116b71112e5e27aa023c61a3c5014f90d58cac448f35
        ]) (by decide +kernel))
        (chk 9 3 2 2 5 18 (p512 [
  0x3e869b0f97fab215d31a34cf91abe1a2e495a063ec989be424ae32214afa1bd4428fe2147f34d361fd72348998d46957c353e5051932531292988cfaec362e95,
  0x8632848a750493aeb6b2fc3797e5b44d468af29c58b5e83212da50e56a4c65137a907192ac8c13e5fe1cd9e3fd0333e4648a9c10eb69987b3fc992354e3e59e3,
  0xd0b7325ea7c8eb78c74839e2d55f85b17e7d9f290a2c7f9727d8b6286061d5a70d20e75b5434cf1869ea799fc3193299878c0d3334d6e3c4d337c75629f20e4,
  0x9a31a4e5fabdea17c5bbe4c1192af1523b8b745a9c14e85bad661b1723610d1149da63fdf6648d3354c55bd5b50ce38685ba2c8d16caec5cf9107b58b63fda7,
  0x53224298bd6821aaccaa2f19987722c868f352dea5d23a3d51d1ecba27c4c3b9f6468379dd0ab1538a70fb3f94f5121ac167c0c819f2798c10de5b8fb234c68b,
  0x3054a62a6a2caf7f99f433b8fb22cb71f6d30d52c477265fe267499185ca2d6ebf0773c4ff538ff4c9f7211f6919a64ccfb60c4eab0d1366490d22c22dea86d7,
  0xd563d4dbad64508bf35cc52dd163155f5d226f57c822d1b3acc4cf0fb31a2644d924851af51224c91ad5548b151cbf2ecaea123fe8f1323673107a4947526533,
  0x89cdcf546e3af9242bcaba5486a96e4696254c842eadaf97acac1d4f513d013d86997e61235fe4056e2dd720f648932337d94d5a4458fe89b14d52d67dcc45ec,
  0x3796246a6c83a626291d6b9f69920e265eaa688b6a83fd1a8d932f55f8baa9252908af16291a3689a34468549335590a02a0afdea15189d544cd6ea3ca479a62,
  0x7996f1d3144696ef51ea2e91a42a467fac4
        ]) (by decide +kernel))
       )
      )
     )
     (br 88
      (chk 9 4 2 2 5 18 (p512 [
  0xa86f51e1af924e83baca49493061a29660c34dec6bfe0a46c57b4a45eaf15116a4a36850a955cde30e8f1d186a0d3422d13a4ab29890735d8652666a0c8dea8d,
  0x165fa36a917e8c9e29f2ba41ea28ca62d52a25f9e240ce3152c3a38356a30522d1b5b8bf4c4f1919f5eb1d07a48c4d9b45f8af838ee7f1a95d226a6a77492924,
  0x99a4a4ad64a0adc2ab1b3520628f5d3e5353c97f5704dd25318684ac3606555494c49554c8c98a3231d03434fad5a6bd48c942788c779a062447722c829e2991,
  0x927838cfab8af0459dca944cfb8991d24a49aa42c641bd0a4abe4266933528e1eb2a12b658ca6aa4cc43e90a215152e6aa46cafa4a622166b59869494c519494,
  0xce31f75d40cf13ac0c69f7da0678d366ad51e233cf93c5162628aa4e679e6ae33cf11bc796a8f917e7899e8b918a58f32345422b65654fa42d54ad9472dcaf67,
  0x5bfe92534cf505355550d5095d1ff0d5c8855764b0505ccad2182883ca5155361a2baf338cfb19f0d9292b16b41df70d4866251c7d8cfaaa9b0d8c931246ff34,
  0x3149485153e6aa3e46d5093591bfc38dfe679e241ccf1d98d3c4428d4695f9353fd093c4e3a1a9a8bc64bc9863febaa6891ce4534f186a72f922e83bac1deba7,
  0x534f629c9ea10c133d7e51e0e458ef55246a193e48549459338dbc44a595a49499aa2aa694945529aabe4918f6e
      ]) (by decide +kernel))
      (br 91
       (chk 9 3 2 1 4 16 (p512 [
  0x2aa4579329124ab96989b1a61ccff458ff47aa46487f324fa9920e4054950cd3165526aa457e20f2530c699166498aa70c5489728da6c22d528698a8da6626f5,
  0x151b548c3475aa6282690a9929c448d723d0b0564861a46c52a46184d9330591a7707099629ca6a92254c0cde46c8d9ca3fd1ec93e8853943e88f0dea71d4898,
  0xaaa62d3838a1828a11e45494f4d0f30d8082d35450a0284a674d574a4c743e8855098b317c973264d329298c1d0118a315325c895cc541509e50581b9467886c,
  0x75a0241d033ac868fa791131e50d4d94d4760e43656a123a22b5d3549bc7483d36fe27cee897c89f0f986c248a9f2a722a6ba264550986a65fec52365793e4c8,
  0xa24253075b55d4c5f2408ba206eb8e9174cccf86a8427cfa41e9ab9086aa49145942848a153bfc6ba0640eba29c5394245a376f50e1a23cba2644c9370320717,
  0x1963aa6
       ]) (by decide +kernel))
       (br 142
        (chk 8 3 1 1 4 16 (p512 [
  0x62861229ccf0f6f5435f22a4e528e6aa528b0d591d9cc727e0ebf1ae6a99e20af546857bccf15086199ef53cd3634d0322af3478235032691ef5395073cd3eb9,
  0x237a9e7072369b61aa44c47a9cb5119b50dcaa8b154e1f2f31ec3db5d762ec5da84c96794714353952f3638d360c4c4c9224695e789d67284c51548d5260bd5a,
  0x152eca749cd53c4a4a360a72a842850d41daa4698e293031f257bd489285371eb2526e8682f63c1e0a1394f95e4cbd42bdead59096d35d0d0a77a9d7051ae4f1,
  0x789ca5451b0521a62992608c53951221ac921a45dea8aa0a8d1d479b14d52eabc7889e434c962853a0ac546aec409174588941df2758f33ad1e1e28ca046f6a9,
  0x304c93141f4fe3cd164343791e9b9c6f5649a65d089265ea699c6
        ]) (by decide +kernel))
        (br 174
         (chk 9 4 2 2 5 16 (p512 [
  0x55c6799e53e21a7f31c4d8ee638c333c9f86a2c5d34dea1e44a8e3829f68d12b37a66929e67ab54469aa7ab3c7a9fe7d8f70d5795930c98a2a434fb3ea7dcab9,
  0xc9368eb4ad1ac518a509e23d99e8bc347d8cf86b9632af1aa45cd51a67dc34d74588cb5c572fcc71aa61a3c22d9e7f508f31bcc333d363145720a5fc5c3ee063,
  0x7fa0a788f667c36861e294b14e52347292a62c35f64ec175ca6a86d9292b3ee1ad32c6b9a2e53b0c6790b3fccf3998675d0c50a4a7a9156a8759bcc362b8e6e0,
  0xd1e50b8cda5243ae0a8ab8d1a2a5172667c942d30c39193ee30d338e2a354a93e6463dbfc64b3e1a3fcc53d4e50d52a4c931dea38dd6132f57f9b4759fe8d149,
  0xa6abfcf114e33d6d509336abee1a1524c61a6abed051f654be5ca1e4e510a4a861a2ce51ca7b3e4fa36aa4d57aafc508eb6281e4c592b5495bfc1e4eb6292b31,
  0x2a35223552313e4a9e4949aae53f8d58690d848f33ec9f1ea4cccf8ba8e8b26d52c31f24dc3ad16f13fd2a44d251f24a515988fb92a85aa27ca90549ec6d27d2,
  0xa727f0ec58a87d8c93c8a727f0e48e12c514ed507922dfe78a661abb0896a89b1054fbd4f3282ff6386ac348928516649caa918a1e4e527cfa2851a222789f47,
  0x1a4d8fa7a8a1819ae7fc5427d16b59ae9a8d57fcc44347d1368d324f284917232620ff899c64fb160a13e2e94ec59a8cf1274f9324d92153b164a495051164f8,
  0x1e54d4344da34a11
         ]) (by decide +kernel))
         (br 79
          (chk 9 3 2 2 4 21 (p512 [
  0xe60e6f1197a98a4aa6e661f422cfaa72bcb908531c7f53a0e5ca547da6631a0a80a862e606e53d86095eff2ec1e57657b8c5d9321fcbb53c0c71a0e81cccef0d,
  0x32b0c353a6c48531b7aea54bec3952a3c98254c1e064945fa86a745c1ff4346d7e3ccc45495f0771845eef6b58caf20ec315e61b247da0f3b11969a06719051,
  0xb49d895a9ca92bdfe1f65db051512a8aa42849f23e6933b0f98ad647d9f27fcc4959f73522a8b9ea7f9f7376999e0fe67a54bf618fb22e0e2e4a709bd8dea78a,
  0xae5aa4545f8f2b932482aa42fd52578f24a8952fd92455034e5728d7a88d11546abc88ae4c91823051a3e9018a9f23e60f050b93e853a54f5468ff38d932162d,
  0x937549211dc3a9f57214ec34cc90a228a8eb4ab8c56dc699c1d258289ca347d0b72508d5d92b310852448a9f57e57a8492aa44ad0383a2e40d35a38a6d05173b,
  0x35c854bd52115e54a6f072370146b9441e2a98a4a4ad353ee32254f914f031f34918692cd60a1442a9f4a09f68d176c095ec990b14609f2808af1f4a12fe6e8d,
  0x38ac8b990b54c9524f52a47aa0a5cb1cfb251ea3e49546a6a3e501484c9a09211eac91eb594d586287035ed35998c917295b564b1526e2555e1e4bf285255053,
  0x6ec31ea99937958e33d58f1b1526aa0b2707aa54bf1b657191415c93146541425aa7dc846aa0249d863561249e673512b244a9485aa354a1232b94a8d5215056,
  0x4e450e0a989934110353a
          ]) (by decide +kernel))
          (br 77
           (chk 7 3 2 2 5 14 (p512 [
  0xb95e5cbd59e0f22fcae994244cdea80b3c849ae579be462a4b914e7d18254972953d84a8ff62a9c35d9e94ccc3055e509727b468a723433e0e6b94ef5405870d,
  0x4a4a5c907304a146a0220aa917e0f2c12a4bf0e54e639f481a345498eb97a8a19e63d505a095f999868d10a609f58b4d0ae848484c76b4ed094c8d715257be46,
  0x12520a64b14a11ea304c9a0a6615e79986c5539421ea8b20ec3207335ca346
           ]) (by decide +kernel))
           (br 83
            (chk 9 5 3 3 5 16 (p512 [
  0x92ae50bc4b6b0446b1cc321a639827c9e3054a8951313051941df630e070d31dca4ec2bc76809169da347d0518685b3e98ec12969a94d3947f6198e57aa5ea7b,
  0x6d44aa4de1c70d1ca549f47994b48dea4f10d7acac8a912a6a470310338e2a38cfb40e9a455038690391a34fec315e3e912a8842a2d515089907344d16fb41cf,
  0x40b949120f092be1a1cc8d26e40cfa46d34849154a9030d4796f38c489821ea7da569a7d142424e54885b6087357c345650122a91c355e42a342e88d2f86a95f,
  0xd8a99840a2b75555ff0d9195945569111564e23c9022bd1e448af3b87db4ce340cde455e76d8b8fb0664a8f23b9f6af67a347a82f33e6e2a54d12272a04fa10a,
  0xdf222c792f8551e51222c8923c2fcee4590c5f2b931454e3143032bcde22a81b14a9354e529a7aa428c85494c8b4adb5e61017fcac8a9eb4140c81ccc3e55241,
  0xb2761dd2b71a265e606ff176182e3296a4a12ff1c6789dc2fc1d034cc8e1a2446a98a7d8353ee9a304bb8685b3b8c1435ca991825db24fa6f142548c52194340,
  0x827aa2e1a1cc45b04fa314928c5a69ea7d799251aa4cd9f0d3ce2e3d43ea4644b54a6899254f98688b1cc897d8d58495dfe8118a18a4abfca9395321c669d254,
  0xd51c70d2063e8a6354e6cf24a8a94264bcc2fcbb31d6d3e87d31c7762857be4c135d2a18ca910d3147a649dc9d9ccae79bfc9b84c9cd032845f9
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 16 (p512 [
  0x15934d1e25d91a1d4e53548d679438b8fb7fc34ee1225093290a0282c34549f22a4f982a4272a5231cb915250c1529396da3d44587772bed0524ec386a34f6af,
  0xf6c326aa1986455a717868f933c23e0a7aaa48cce4bb147469331f3598588d3148111af32aa6b9770b9182c9bca19229931509204fb7f86d4ac4aa459e252e53,
  0x648cf25707618a940436b544a9122ebd431b95327314351d277f85d235e649d868fa692338ce5286fb20269a863999f090afc8d3b45ccc7da3c4ad3383a029b9,
  0x93248dc6c755c4ee664ad861b5214e499d0646525c707286d7045bcc84b3c92b8e0eab8839ea639393924ae312ac341e6e7f12a6a9151eafb2a46295341468a9,
  0x645e36c747aa47c8f538c573ee6e50d3342c6f6b9213e490a2305273158b9210e699b3c7f1f272bce0e20f414cca5a728aad68b23c799f3176392559cff11946,
  0x9b0c4c987172665d9dc2fc6a9cb072f8fe2b87320abf394eecf1073d4cf61b5d1615c3ed1ab93243b8ae0b65d9dcf64961621ae38bafc5cb5ca69313ccf5435a,
  0xb89e2b976cf2a28a9ca24ac50f97f8f6bf30c639cab9a69173ecf91ec3ee4e9b972ff31e1a8f1273d99e5d98a1ec8f24e32a0efb11367c95727f28e2528d21a9,
  0x4cd02a3d35230be61c5c469721f57ec720a5c986d717e2465cd360e6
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
private theorem c0_sub_3 : ClosedState 218 (0x2000000000000000004088000011020000000000000000000000000, 0x8000000000e000010000000000000000000000) :=
  (br 80
   (chk 7 4 2 1 4 11 (p512 [
  0xc4fab498a4614c9aa873156cfd7d88f8591577afc56ceb6697e67c6422d723f4d7416b63be623bd413f47eca62a20b2b465d6172af2fca791886bed0b3959e95,
  0xfb3aca7b5d0d13e39875c9cfb29b3448d5175c147d9e67e849bae0a1f6894ad9a33505a7d6
   ]) (by decide +kernel))
   (chk 9 3 2 1 5 17 (p512 [
  0x91faa0c542fd86cf112608f33564e679862b5d69f4a84ab4c486866a96e699434ad274120a3c92a4ddfa2555a669d69f529051d679d44808c77e99b4130e46a7,
  0x29fa305a630c2bb54a5ca498b34ae99b217d8499a705335d62a49b91271ab5e61ca6695e9121460b14324c1334fa86a64f23f449b0c4c8fb41586eb2626a9868,
  0xaf1a630526d705b7a9fa649d68ca7d5a099a08f3ad8aeaf30cbb986bf918a5d65491eb9110d419865fc14c9186931923395e5fa7c3ed5b1967a54202bf415c67,
  0x94a295055cd74fa1e454bbcc915f05868a90fbada2aaf668a9224c1157578af4786bd0cd3a0a943054a8a97282a7dfa3ac262893050b49932bf19c6f0997da1a,
  0x88c86d57d2234a7cc508f5b94a993c8778a59b9e4bf9684fa2499414bf578812166a91ea50a95fcc4a3badf6cd14a6aa0a27d72415862e57e5483cc451541482,
  0x5ab6a9186af07d7aa662a38d0b24efb1015c845dad5a9f2822ed3e4066a63aa4186fb4fa3c569aa6390a999895b1065695e9112d7a95a9991afc2b691afceb8d,
  0x5982528996a91b4dcd538d3e3bc85a6445a4ca92eab430d3e568bb858851ca869f653d274f922ad6095e202e30d593becafad8fb0c37db3c57b05320fab93248,
  0x4a1d6289935d1ea8299f2d54c842ee4261952354a5828891e482877444f272905699f6ba1aa9bbaca3a6e6aa9e63c865a2e6eb38e3a5f480c15315255986a647,
  0x9eab9304c54f97324cd318e5799ef54041f52d719fa699d69f52c143ec466ba828fb96ae4853053e62cc53ec7ac6c79a5a69e6c799df0b0f596d0456ebaa0b55,
  0x35431cfaa524cfd0fd608d2a79594466e8ca7c7989f7eadc0da86b54f5548eb33c75
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_4 : ClosedState 218 (0x2000000000000000006008000011020000000000000000000000000, 0x8008000000e000000000000000000000000000) :=
  (br 83
   (chk 8 3 2 2 4 13 (p512 [
  0x51fabf1aab11e66aa8264a54f53baa47a8f1588d56186abd68257d5b71878d354352e1a12a6abc5013d4cd3f430ebee3548cd434ab2be2c4a569bf4afb8d8f2b,
  0x1cf12ceeb488f115a6290a7720262a053233d423c4d530d2a2931341ceb136b718c6a92acf45c34a18eb34ece33cb745875b3c8b9a86ae558e88886ab4d51ab0,
  0x4747e98a77534cd19a559e68ed2456cfa808b11ed2a62d748092b111624098e0eefd3
   ]) (by decide +kernel))
   (chk 9 5 3 3 4 19 (p512 [
  0x70e52a5aea386d2b4eef5558372aa83a2250a16af1ec5895a4595e31afc569155297e5793158a6c1dd6f3c9412c48aa22509b69a1623bd1d1f38e1a56aadde95,
  0xeb0b22295b0d5e32a8895ea0bc4e530dae3c4f5354459d6c31fa3c5d67a9aeaf14a7ec2d9e111a78eef34150b2ce789e6534fd434eeaf28ebf33c2b50d58a82d,
  0xd5d524bca863a972b88b34868154b2869bca5285fa2c5e62953642c83b0c61baca18faf55f83fae477152f1354e50eeeb3d4575353c4f56aa822e54958bcc849,
  0x77a9416e5599d0d46d223bc3dc345bcad32102a52a50d13675adeab8ab8d9014365a910ad506929903c532af30cbb508c7558bb2ad4a5bd5b57c868bf77d1c95,
  0x9354c5497a90d264a915a428fa2fcb72bd223d47d54855ab53677285deb10f37e885942fd828c13cc915895d898f3524719d6809fb2b1aaa0963355495d356b1,
  0xf55afc638c73acd7728b793645b1cb78999e35486bacfd82845b94c71d67e96e7f23663d6cab5f8d71ca55afc5d77a841a516488d34b4a11aef138d5a6a8fd79,
  0xb4c7488ef1d67a9de771eb0731d3210786a36e53d4c71ea72ae4af4d8ad8691fd524ca2c54ab6a79332b13254b3aef17295ab64ca6d6e51c324a9729aa56bbcc,
  0xd52149cbf5521fa851e27aa648955c148699e6b98e41cb731d36434d733d5a26c69adccf35d562a463a1ab71eacf35d33130eaada9655e6a0c333dca7aaa4c12,
  0x62a648916f3cd8e6b85d30489308d588aac62abc75ae48690d2dcf54c82665663912
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_5 : ClosedState 218 (0x2000000000000000004008000011020000000000000000000000000, 0x8208000000e000000000000000000000000000) :=
  (br 133
   (chk 9 5 3 3 4 19 (p512 [
  0x39ae35df6ab2ce138de4ad434454745531778ef7d8d73ed529311b4990679a6c63a4e779f69f28e4194749de68d9f6af52a0b211aa5c93e4dcaabf5ca59e42cf,
  0xfa588894cd0caacac57ce62a2ad6d57431c8351e8693d3451d8e57a3f5b798d749c93a25f6106e53143ea5a9915a3e8f29524e55bed82574cd988ef1193bd276,
  0xde2fd0518eac97e55ddee31fb2995d242e4f58a9521b4fd2a5126084fb048956850afa579b47d3f47e8fac128232ab6b2e515a6a9ca4a83bd0d4144a8e12a4f8,
  0xa944cd434ad8e779ec779faaea0a8954a5455aeaaea124c48530438c9ef55f8ab295623d4699ea849428fa5449afece23e99a960a1f43bab51d04220d5abf315,
  0x2fb23214a48d0dde95c46ba12277d747a9faadcac9cb043d6562134d3047377a24369fa3bd623f57e3bd9a3d4ef4fc555e284a08cb1515d778fd9592b828c766,
  0x4c6aa249d39568fa64d39545557e8bf3068aa134d334488e65359a3ec7742ab427d5a66ce5de3f42454a98bbc4c99a5f91958b1c62a247e858bd4fd4258f2723,
  0x2aadb34668ae778ba37a95532b1e612dea509434cc54a9aaec54be9aaaaa8250a2a66cc4ad304ae95a5763260a95de27cef414fd14a939fb5d04d7a9faa995ac,
  0x559aa35543315fbbc0dea57a9fa34d8238d7e2bd9a2ecaf14a792846694256afcc1779370ee6397e9b9fae319aabbbd3e2fc41541565c677a25151de224a14b6,
  0x828e3ad9ae334bf55c9c5fc445070e3ee322ecafbb9522a4af8a87731cf60f2629f654d351544896a36bb989332227da243e947caa231509640b044ccc721552,
  0x2ac3dc149134c54932bf17e
   ]) (by decide +kernel))
   (br 103
    (chk 8 4 2 2 4 15 (p512 [
  0x661a7d3f60a35436bc4fb16327e426a95683ab4e588a54354ad7d9d621afd548509fb0d589ca12654bee260eb1fc75b045fa2caf86a32fb3c478a1afd3952b29,
  0x72453d537152d77e87a9f66d1f6acc3458986fd458af8936bc34294daf50bf2e4c11368310661abe1a15ea927ca5368a4c3542eb1e28d9d60815f972eb57cd75,
  0x20d3e4651627d4a54bed633521a15aeb1ca82aa4114c9568fb6ac366a1aa55b950d8ec4c648af8c9d6545e251d334c43b93f1b2bc4dd75a884fafe62f186898a,
  0x1f5ea18777759ae4dd4a3acf188cac7a9fa6ba3ab12125ca3672a6e7882b53e27cef471424891654a32a77da0a6b8d52243ed3e6aab4596c6a19866ad76422a4,
  0x72bac80c44548a93bc1452912429e27a8d526e55bece53c623211d63d50d82d24
    ]) (by decide +kernel))
    (br 82
     (chk 8 5 2 2 3 17 (p512 [
  0x4bcc848ef3d8fb6aaad2b1114e638d326af54850141c5c90271bad3e41cafcaca08f695bad0111e839aef55b8fd624d738d564acf535cad9a69096e83d1d6305,
  0x2a849099bbbd6e25632a54b915eaea571554ca46aa6a9598e1729bbcc57cf33cadcfb908a91e5013ed9a354cd2a42b4b93d9ab21558fb20e90a4c569721e53e6,
  0x9ae869b1ca9058bed3e5595271d1cf37e850bcc7d9e6fd28f1966cd49aa328a8f35047b136ab7e8fb12aa59156a9194253758bcd5f15aab778fd958a5bf4cd2,
  0x344fae4fb324c71aaab18ea3cb531908b11de90c55534d1de505194068e263213bde627c5d192356128ca54355e6a3c847aac69a534c927275a9b190d5595e7,
  0x12d2ba90c5490c6469a923c95d335de34c7990ac452d513ca5a8aa1266a323d519a48790cd3dc25154648cac5de
     ]) (by decide +kernel))
     (br 74
      (chk 9 3 2 2 4 19 (p512 [
  0x6b942a8db05a687d14e932127db0d153943ebceba23282905aea626d558e33546918257a7c3d83da2cafb28af4fbccab5687d9e4f10f19aa56eb1f675c659b11,
  0xd33ecf33be623ce2a3958e7b55ca4b691213e559874d1867d7a92b12b61b048956cab7e89a94e69a729f0b938eee53b0dd70524279a563955227d72325191863,
  0x861317ea2ae53252b11579bbe823cc5cbac28eeb86a32c31525c8a761abe7b09378cc5aa304c73c4ef142505fac30d5779faf30b97ec55622e4e53bcf11e6778,
  0xbbc558ee1f57233532588931bcaf56c853ef3172569922b4c5152c9b28a92b68e1fa27ace59dca57e56a70fb5f94e3f656a120e7d8e5539aea920e959ca7dabd,
  0x261a24589aa0ab8ab345d41cada09159cc85350993695aeb5789bd042be969bb1c286128c87ec7e6249dd73515d3d64e4d53675a4c1f69a81081579623e90756,
  0xa69a66c1caea4e72c542e9fa66a2434d521a74d588b14c8594c5567b6381b69aab0f5a6ac4cd0fe7193655ab5de1b4c32b4cd2ba72941464c32c69b151de7290,
  0x7e44a32fb61bac2b45347f13cfd61967a0b941e4b13e875d9ca934c154c64d9fd5b211fa2247b7d8fa629dc3c526649c6629628b5387aaacd3284b92c42635f2,
  0xc6c309f7d94777a24a386724c619fc7b4f94730d4e44d1b698c71b436b0dae50cfb18aa596244d1ddf311ea7e8fd435261aefd61b043c54e0b70d534c94853e1,
  0x3ecef38cd310d7d9
      ]) (by decide +kernel))
      (br 102
       (chk 8 3 2 2 4 16 (p512 [
  0x7952ad314c74cc44285e6618f31de78a0b273ed1229ca924e2c95a9f11b54a3262b0c93bcdd655c93a227d8a1554ab631424c9fa888a18690d589e461c6e6335,
  0x38ef3ae6e0f76346c8dbbd0d2be922627b3aeba41c91156611dd023cceb2831b2bc75a8553291defb04fa567d40552628f24098e156839d72b488f11532125a5,
  0xd3bc3bcc43be3739a490d0ef314e4759431b54c748d9852a454c75e625aeb2a4c70ad57a5af33be421123da5af31d679953211e6efa48893ae5741050d6555a,
  0xafa8e51cee46d013f552892628a952409faae8af31dde0afa4a42c707b50a42448ab2855b092a490c569af31121428cd34eb20f3977a1a3bc56aaa779887b3f5,
  0x10128e4c942618c77ea03070a72653e5b9861271b54bac
       ]) (by decide +kernel))
       (br 88
        (chk 7 3 2 1 5 14 (p512 [
  0xa869725088ac34988ba3aa2b5d0eaa96a8b72ac2dcf383982ef56ca4699c67783bab58234cd7354ef3ee620eead17650cf5719a63f4d53d5f731a393122d8735,
  0x6c841153ca127d2aca1a683fc1d5aef1de2dcc33ce864350999850a36ef4360e2e5491563d682aa942ef2b50d9887d435831d0857a8f51b51d434fd83983052b,
  0xf551d190fb493f49689914e4ca2ca90fa9f6a90a29c9bc1d315
        ]) (by decide +kernel))
        (br 130
         (chk 7 3 2 1 3 11 (p512 [
  0x1434a6b1c5398e619bc369077e9d68554a4c888eead95b355a63d9820fb5f51d0d0c3afa8ef50fb01292fd838868fa3ad1dd69f1a6618a93f44fb551262982ab,
  0x3f4d31331eb4983b1ceb0f1629073d8a96ac8422daa6990a78c344da42888b91fa7ac1c86aee95bad52c310d3154e5098e2644c94269b1c6ac356e2858657d2
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 17 (p512 [
  0x598298b5ebe3d48ed7475c35294ac5c9eb215b8719a65bd1c61a3a409af670b93249942872e3cc94855a2a5aa2b4e5609dc86a532b282948f3989ae60b1d5713,
  0xad8e9090714772a9ca11ca3954e6b91d83a2aa96187a91d354ad1ddca454c5192ad45a9c549424083cb14a94cb1de61ca60a0e176f33b90795921262f345a9c4,
  0x4cab457e869b8f12eb162239489232c51ca5d1ea778989d6a73bde6354ba5fab40baf351d31569a53c5ea0baf14258b5d9ac84458ee478789fb31455073ad4e5,
  0x9d6a73bca1adca1ace3f8628fd3429cab326ad9d6992a6825d568c1354b905fa2c8326d6e174ef394a7a24448baa3aa5263955657d2d2dca7afd3e4b5371569f,
  0x25087d9cafd54b0c549093f4b9729aa35542b71ca77877ac70753d6e50ab4354ad7185f30df6ab94afc9692d6a8d554a9a112548fa428bb4d574f55c86f20e45,
  0xa480b951f2ae8ead889772873110ac1053a4df660d2c999a67dd9c7e8fb568ef60dd456a3a86bac6a85d435f646c4f8e554bee621b51d75b0e6a122a72845397,
  0x9bf4839d646c75d756e618839435b986eb868e36389993150706b3aea50d335bd1c7b77850b4d0d050cc507a3bbc7a9ca449e277b1d2628eef5587d404c13542,
  0xec5b9865c956e51425cb54489826ac448ca62263477798224cc375cd483ace4645d9a88aa32a17786d18b19356baf30ef0daf3a68faf51f69aa0e1727acc5157,
  0x3
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_6 : ClosedState 218 (0x2000000000000000000088000011020000008000000000000000000, 0x8400000000e000000000000000000000000000) :=
  (br 74
   (chk 8 4 3 2 5 16 (p512 [
  0x2ad2522b4c59a8a0ab49d13a8f7a9293d543314d546862aba61cd56d396422b48d5f8fb66c64ab923286fb679591df7314d3338d3e302fb6187ab0c61a0dfb0d,
  0xea4f89fa5bf521444814ebec7e96d7a8f5779c618a889cababbcc138e2a3d60a8d2627c89f326424d46e4c4592e47aa6afb1357abbc84b8d4a3d5fa1ab353f65,
  0x2430ca97a8f55d5de3be12454e3416da7d07d23dea3248123dde94a743bd8aa4b344799e8abf42834949dfa1525cd74fd7a857a92fd9a9491ea3b9f54e3f59a0,
  0x5295e2bd1e54bd457bbc77c
   ]) (by decide +kernel))
   (chk 9 4 2 2 5 18 (p512 [
  0x94059a4cc27eb6a1b8ccf18656e86fb15da1c2d7e08d62d74ae857cd56d3ca744eb34aea6a6a8d55dab4779aa799f72d25a3ed43a087a9e5474fa1666a964319,
  0xcc5da4c0ed7356662a5a6e51e6afb13e618c327d9ae326705a18949699aa5abf15ecd7ec3418b2918b352d2a094a40b12f54e96d468a1cd61a3064e66671bbd0,
  0x4c549b993549e86735f89d8a8d0e6ef526e94cd488cb4adb345393e858c529cf21e4cd42d4a396529d90bec759f651d357183369671dcc569c7234eeae1ccbb4,
  0x5fbbc37898c457e4793a66891cd450e6a88c1491b34506ea9ac541a60b39719316794381c0430dfa88a5244549315353f501668a714c88a8649ae4b6a226aca4,
  0x89a8f534983431c65c9e7310f5316874b0f998b34a5972989ea1aab931531305799093188cdcf21e4bb05f718d5998ad41a7c8587371a6e94a4ca1ab699add11,
  0xf2a62a182f5395350f53ec554a2dcbb3545d9d67ca4cab9f2859aaa5126409aa9914aa91265ba749e2863e69298b14989e69ccb4d526e4b6631515e848d33566,
  0xcd526b430df232d62ed6b988ad27cc32a6865ae93217a9d619af30f54d5e6a8a12829cd4f40c9cbae6e14e792ec8f5fb8c7a9ca8ea6a29329a09491c8bb988a,
  0x3ca368631e924c53a1e56b9bc849a8b9a1a926394748ca1cd64248d2713e4ed0cf2287214cd059b8c798c0ca1a4e9b94950d9f0b15abf22a2b63a51cbb1e6423,
  0x13528e56d41262
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_7 : ClosedState 218 (0x2000000000000000000088000011020000000000000000000000000, 0x8400000000e000000008000000000000000000) :=
  (br 74
   (chk 9 3 2 2 5 19 (p512 [
  0xd2fc99abd9a52c9aa5238e8e4d693571fe1f7494c5823ed5b67d0e1a0a72bcb1759833504eeaeeb305fe50df63acc177c342870d50582f519a7a91a72a951f19,
  0xf3154fc347aa72888c53055d3946095ef52bab116f5f4e39aada72c853a1eb35505391217a9ca2bb6b4a57f312d2be937396bb43569412fcf54687f9f684a9ca,
  0x718ad4ae77431a61bc8f5798e3c8cf3ad168d5397749c30686ff26a71b1c9a9f6af2669b9f24cd1ba48ad9db4c46d31958af3b88d56bac24cc375b3c55e627e9,
  0xdd67a8b16093150c937c97e831425c916579d6c31052356250b8c619f24d56315479094a5312666997d4cd0549be40a19595aeb3d6ae7eac47db0c354c35fa56,
  0xc830e6414c1284af455166f638b930cf9192bf1f29a87a64ab43ad5a3f5422a5f261a347c9823058e759de3062a6bac5260c12168ead98c368ff7598263a4c4a,
  0x934d5218ccf5687ea369bd4559172698468dcd33b8fd55d0749292ba875c8eae69ca43f652a1c555e51d3b1527d942cf29235e769486e8aabc5f95ec34591548,
  0x126d4ae621d695ae5c6264712ea5783d1e4fb5d246ada7699a6efd2bb6d7a8c52fc4ca22ba8b1394c52e4fb5d0b94a55e608e345a3462b35df1520a609a6468f,
  0xaca83352469ac856d3e55a152a533cfa1ae2c481268c32a4af3193147a0c29d86579aa794e833d3b90db51a30cb4acf51564a89e46b81d5bd4a91d05faf518a1,
  0xfd484f90f34d4cd889f33116d4d48d8a5a498244bedfa272fd4c622b90ef294a7849f288b14a0a167c93930e9cbfc529d73771c145486ac855e5c864daca5192,
  0x2a285ab6af2fc89305f6
   ]) (by decide +kernel))
   (br 71
    (chk 9 3 2 1 4 18 (p512 [
  0x3192628a9824dd262628a983430e6937aa022a4a12624160289131adc54c171845cc5351ea66a4cc30af24cd2737d8ff3d4669ca4d51d3954257a2472b0632bf,
  0x3af5234a560b8c505d61d644a749109f5d94a57986a115e61bec7da3a8d669823d4d54e48690d9ddd4cd0c64ed163349d4fbac0f3577ab043365a574cd9aa956,
  0x50e0a20a734d562933bc34808711393a2b72d4751a4d4f21438a9d6bb29431e5661a3aa7828ad91a271a479139959054d636eb20a7aa95624047aac505818419,
  0x4c498cd5f6cd13e55cfd58895d5d47828d73eccd2571b5d56b55c8d8ca2dcb135ce663dcd264753545458a2a82bd498cae863ed05334eb618af0da730f246d2b,
  0x4b4fa4d4a91453a8325a4e9e46ba068aa35ea1374191af552879cb4a530535474ee0def5455ab3111d296928aa623cc8d138b72bcd2225153bd033f60214b01,
  0xeb04f952537819d7050e22c8ab9e72d7c860a0a50d2b45a0c96a82819bc8d528329f4a510a793528d8a9050f955d2d25af3418c14d5f62951af51ea75ae692b1,
  0x1eb431fa75983351fa9ac2480aa3114a430e028d9ea2ed5ba191b40572286f53f4b99b8f50c64ad4eadd0c7aa568d8e65da4dfe0994
    ]) (by decide +kernel))
    (br 95
     (chk 9 4 2 2 5 19 (p512 [
  0xca7c34dca669faa10f556a6446dea7eac52628677578c12a3354842a30d4d68688cc460a2230dab295398325a9abf5110bb3fca998d0ca7b4c98a4288ced16fb,
  0x18f531ce53bc3fcefa3a66858e342cffada7c3c982699caa79894b53c989ca8099f5721b4350c64a38bba19862174f50cee214e510a729cca0cd4608f54d5765,
  0x265aa7abfc56b4ce51ca6abe431d2634cee14c6945a354e0e645dad290a66aa3aad15746e02e51caf9508934a480a1a9a9e52d3e59b31292678cf18271ab6ffa,
  0xc794fa156e2ed1b1167cab4116f55d8c63d5de3c9f29f2a56244420ca97a91220c69568ef2a49f3eaec3052d7a8831dc8b6aa6b6b1628d9e53248d3315b010b1,
  0xc416828a8e533e6b013bd16a10f5405167c9ca3045da6a728f2b92223e4429ded6ad4f8b5a7c83116728a8bd4e534eae27e36851cb11548ad3d4430ad45844da,
  0xb5217ab06ea474cf3f41630d297436099ead3366b491358088d1e5f26791246d0d1c686b1c72a1a7917c91498b124caf1053952657be41ea02893983f5930d56,
  0x2c8b55d9e50d1b7c92d21b4346e4627c93264f9132cd19e7cab63fcf9ce8893e5328d3f60a4352d3f45d8fa4b529ab9fa48d0b4059e530b3cb5ea80d6c4ec7ec,
  0x34890e63fcfd4188930ccf4588b3948933cadac52622a67d0d370bb22e2a67db4acc353eb9296a885ca7ca72448aa6aa929664c36cf010ad9690a90a3a50c96c,
  0xa1853a2c77b3d3c3fcafa192663ace24ca7234e73707aa8f334ee5aa193b8a8ff133a8d9d6d50c29d666a46d2b33cc119f35475159b84526737246679a4c194c,
  0x455fe71c9d59242aca8263cecacaa267cccaba969199f351fa0fd163b93b49ef246c93b8cff28f35
     ]) (by decide +kernel))
     (br 83
      (chk 9 3 2 1 4 17 (p512 [
  0x594a66a86623ed573f43d4a163952931f67aa2c6391631ca922eb66bc347a90a82a727746899a7c730ad9a94a7aa4c529423ca2c6690d7d9a68ea449ca3632b1,
  0xec3ca0aacb8e870d19a1e4fd35dea48cd72a282cacaba86e324ea11224f9de1a4355a4843cc354321b491ea86a2ca17d8f5434cd0797aa3b691ae7a9f74118e4,
  0x9bbd5f626a8eb8cfb66cc47a8734e8ff3541e53e619aa9d1ea8d909433ad313ed9a8ec645793a1c695d5e0a212eb3d4f934c4f99a9abf4f2335051ab351f2a5b,
  0xd05210f590a2ac54a51a26f2141491c04a0b153a3949d3f4c5509e47f9233e49995f1540cfd809357d93556b3446a92ab9aa2a4d3324791ea3ca75c63e5396b8,
  0xf017fd0c246ff809ea9d04fa82ff809eb490a4a86bb30e02505eae32b6719eb37157206414fa8d7a89a9eb37525f7211ea2658a5290545521b6935405fa0f582,
  0x234abbd49ca827ecaca0a575b06295
      ]) (by decide +kernel))
      (br 88
       (chk 9 3 2 2 7 17 (p512 [
  0x86f54355b4f95efb1754354b6a95a52a8516274751ea22d5b3515a8525aa533522434779f6609d7350f31e49d60bd49a9437aa952647447692a0bd47ac351b19,
  0x74c13ae1a16e57bbcc71f661a747a8306626f2de3a42d1d4e95d29f75285213ee5a296699c75726b4386a7d061de9f2746ab4c792e63cd0c6a90a34d3aa5c342,
  0x4b6d6a09425d9a71d0d55d65a50c353e15750d06b3ab2f51e41ea3aa115d7ad066a35c3e9fe9ba1a435373c8a52651af51ea869d72b8acc43d4fb9a9313063a5,
  0x7a94a6a8f5354a55b9860ae3ba56cf1de869a63cadc2ddeac31c6275eac74590d38c6391a7f96e5055d5a68631cb78dbd44b51b7aa9526159b48a5a08c196bd4,
  0x4fb35ca19f682be48d867418caa50a5304fa9a90a4e9fa7914a6b9de8d7a8b731c3ba7c60bf44f9057c90560d5c306929ad0e1a2bb433f4ac9fa7ac362a930a9,
  0xea5a8b0f93e9f66f2d2828a53e92d305f67ca0c7face5cc55ea0eb5b9fe9ac1469a662758271cb4173372b4e31ea855986a7c7591d2b59a5c87c9d72b8294341,
  0xc5dbec474ff4dd5e8d16e3fd066bab4458597aa3ab9a489122c3fd16a3adc48ea22453a6687ac6cfd46abc41575a4a6b43869dc8e875c151d719f60fa91214a,
  0x791bc13a068d19ea1a76fb7a86f3ecef2349aab699a2a2dda652e532b8684ebd5c640d5a8b1163788b5786f1e5761532d3e51d4888b2428e9727fa6eaf4686ba,
  0x12b1c4a92e42662bbe59e1ff2b3d58e41431e570d1523ed3a33cfb1bd22f52e55e4ac8a95a15b7f86a4456a64a4a1aef5ba0c828592b2639f457932
       ]) (by decide +kernel))
       (br 102
        (chk 7 3 2 2 4 13 (p512 [
  0xd4d41dce68157bec8c88c9dea13ed5e2648ac04629527d1054054a759754b47d8aa847c8a52a62a8ecc48ec653e25a6aa0a95a7c4658a7da0282abcfd2a4ee8d,
  0x3a52c053e14ac54050d2655e274a5101529329f989e47f86f5494a46c812444ca128d95a54de4296d240a4e8dc2c54987374f87322a294e693a255ea125a9a8f,
  0xa921a71a7caf10d274c35b94a0fb0d1
        ]) (by decide +kernel))
        (br 144
         (chk 9 5 3 3 4 16 (p512 [
  0x45acad2e516578629ab2d2145ba7467ab42e4e2429aa609e53e4b45c9e4679d660a74b5a6e13abe5dab526263574e4f3292aed1ccd9aaa0a875b292aec2d4b19,
  0x65dbd47f99e9bc153e414c55788dbd4e31528298a57eb47a931ab9059c9f76b4a53a11ac6a8260932f54254a1df1d1def52061e74115e4999e8d7aa125d56d2,
  0xef27c4cbd56e27ca909f569722edac791ca698f2b74e8b93546b99e6aa2c35df293116c725a3bdaab7135182f5454f29f52cc422cc33ad8a24646a62f5548fb1,
  0x98e81ae4729c67aab53e4543ec8da1986f5152b91aa628f58a9e4a1c155f370f535d2630c5d9272d3246a975522af5b1ea7d9736b1aa62aed3e2e4f23fce5132,
  0xe6a20e765756d4e5352b22bcc13c906f504ebd50b3cae5de575357dd0c264a97a8f51eaa91523d4c527ab47599e9d0c77aa82a5498a5105419f646bd47913960,
  0x38c919c75740d1b09348e76938ef2de827d09f2beaf67186d726a729eafb2ba15f5d5c4e356d5193867d1
         ]) (by decide +kernel))
         (chk 9 3 2 2 4 16 (p512 [
  0xfcfd678af7c87aa1a4cabca930c529529315e529528b2ea369218e7fa4c8aa2c7fa2a9a88a9f4f24ec040457280a064689d63b8cad8937f9359589f71c354305,
  0x2d8d939639fb2b2024ac62bd50669a7446dea7e9a6b914ab3a027598ee31869ca3a282ff4ad07430cf46dea27dc7370bb32532579526b56b4ec342bc9d918bbb,
  0x35cf57fa34809eaadb8e8631450535546868dbd43398ee39b88dd455955c75a573b152b5cdc95a36ac98630e87352e699acea1c761a504579ff1b139aec04267,
  0xb013d53ee3a784767695d3d0112d3f6567ad06b622c7933c50606d515e20e8256d3e26b417a8cf95bfc4ea6a7a87d33c8ebd44eb5d06b91ea2bcb96b91d8195b,
  0xb5d4685798a39cd4a0bd427d725ba4d0d4ec6427301a5a66968c552c52af3393f68218b57566762952349ca3cd448e76a0a6af54ac18b1b49d35809ea931ea14,
  0x1ea63daa5e4f55cd0429602869033059e27ca52747313e458dd5e46d433cd0363cd4869865d98a1df353f683090c980aa31115e55e572914a3061a21
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_8 : ClosedState 218 (0x2000000000000000000008000011020000000200000000000000000, 0x8408000000e000000000000000000000000000) :=
  (br 74
   (br 140
    (chk 8 3 2 2 4 16 (p512 [
  0xb103989f6ff1f6937a8eb18e7d90353bfe1a8d17e4d51b60c838a7a1afe1aa58f57299b35642304b9274a1498b12748d25e06cf0c5284b926c9d4b8973ae0ec3,
  0x38b92c5de0e53d466ad1b57e31d3a2c4c11b4b92b4eb27457d4e3b9df6b86a4c90a568196d57513484308d275a4d0372889b1c975e4a71d4a3a4cff8a863cc4f,
  0x8f130833bd034569a7aac429d5a2e4af2fe9a172a52c4ad162af11e7d93aa77a8529b62a1b4a398e2854eb114ec986bfc0d372b54ff3c4c9568629aa7a8f34d6,
  0x25c8f31cc5324af0ad275aa38d9321252504d5909
    ]) (by decide +kernel))
    (br 97
     (chk 7 4 3 2 4 13 (p512 [
  0xcc1cf51e6469ca2ec4c395aa1948d7ec3552971ae5f86f23c49afcd75c9033acd7678d72fd1aa121a4844a5d690c352e1c47cccc909c7414e60e5ad1148e56af,
  0x112a91521e454915094a94d9be0e2a68ecf23c9992bab8b926ca923afc8691a38cde1126b9a53a1aa8aa0a7
     ]) (by decide +kernel))
     (br 103
      (chk 8 4 2 2 4 16 (p512 [
  0xb291312e656242ff3c52b7a8991ca81cce0e20f3b4d5432534725c579621cc7da3a9e1b1521a4899240c57c8a4a6aec3a8e355034b8bf3254f0daea6626e0f23,
  0xfd27211431633386a42529ca82c6c6a98220f055cc44868a4c1cd799bf4a69033e55b11a7cd25fa0e7634cd032069718257b5c40d1a319f6833261a4c481c35c,
  0x18140cf120a35e1b5d0bf3fd5d49a06a7206a4a633320a7c8b12bde3392764acfb265063d50566cf9354d7a1895a3479324978186aae4a72
      ]) (by decide +kernel))
      (br 73
       (chk 8 3 2 2 5 16 (p512 [
  0x53e869b372b4d4f97ec54569522c58e1bd071fdde5f88d0cc989829ad7d4e1dc6297e60a9cc712136bbe8e35cb91d44f2a429cf5a6a26ab97e57656a18cdff0d,
  0x44e3226416b73b4ce56162b689f312b227a97490ca9d9494b0eebf1fcfb8dbf47a8b1368c73e5053acef3c45cbd4e34682b9e28d535fe2e47a98a5c94a5935c7,
  0x83bc4e51948d1e45ca5654a96421f283c862651c9ca66c78dbd48d91b9aa661f278cad1b3ae7638cc129a3ca868dbd5133adff050f2273473fce24e86b9825fd,
  0x7ca2278b5cbf1ca44ca6c1daaa721278b1c48477ca51b7c8d539622575e3470eb949e2718d54d62638c9ac4d8e4a4c777bcc534bf5397263bfc3fc79988fb2fc,
  0x135
       ]) (by decide +kernel))
       (chk 9 4 3 2 5 17 (p512 [
  0x498eb7ccc63c242a51a56a12973786d20a7d94e3ed42b1256989313b9f69928629ceec90ee0765731cbf35eba0d2fd152d553863131544775da19437da35ff0d,
  0x364ad1b52c4e0a48d3926458933311ea988fd3d562b9444819ea6b9c67ca362aff02f2fd4e3fa0e77933234c940d2e0dd8e13d0731c978483b8e363d357f55c5,
  0x38cc1aaac438cc2418ee3547d3c942a51ab117e87ca461546d98bd446dae89a8e48d5b51e72fd263291ab11468b914ee30da3e87d35d433b9721b51af513991a,
  0x3153f51a970f6af9fcaaa9231e628f89bcc71a264269a304991b489354568faa516b4c962648c729d4a46d1e1f4f33129a3c8fa32be47dae5ea14e7726278942,
  0xaf11ca7eca43e8a526477a36ce58c54528b94a5ca2bb478ac8411a972bcb2629bd361bd3b758569ec468f26288e2f13c469324c4314d47ec71bc568f9528e518,
  0x94787b2349493a41ab4c931d2e2228d1324693463907526529a87aa3646574b13eca5908fc7a9f6548e3528a13ed326f149839437a98d5e3bc7aa22b91629d1f,
  0x79e2a4b1c118770e3aa98a7ac1ceb578aebc471bf4554a17ec4d8e15238ceb52964d514a57b1452a852e6f0ee98a0e1927b2c6422c62a2343d47eb129d8e1c72,
  0x3f08ceb14244e62a48577aa9cef2627aa0e41e26972627
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 88
    (br 140
     (chk 8 3 2 2 6 15 (p512 [
  0x13a84193e853d47aa6af11e25ba0e699d53b0d266c28f55294d2947f8baf542c543a8a382e8d98685868a58bb52d333dcc453b3dea1bd3b5292b0c741bd62a8d,
  0xc53a1f69d4759ef52ea2fe562569cb549d639313cceb28e9dbd6432d13e53899a4284a14a7175aa488a74d51b1264fa14a11ea9156841d06478e242a7c75a6c9,
  0xd49c88f4ae769485fab43ad5a4e9c44eb3e6a272ef31ca7a67038e9710ba4e95a711e542d5126619e60ea4c4aabf3c4529827da0c77a455a30455182833c63a3,
  0x25365142ef4
     ]) (by decide +kernel))
     (br 125
      (chk 6 3 2 2 4 9 (p512 [
  0x4345da728da7cef1ea28ecf94a423d5e63e677070bf7f99e2fc679ecf3b3a0e51cef499dc35485869f281a92276f52953550e423cd393f626a7
      ]) (by decide +kernel))
      (br 80
       (chk 7 3 2 1 3 11 (p512 [
  0x72ecf9898c72ec933fc9f8689318f233fca7ad89c3bdaa17e7d1b57221b054688d539fc27cf9839fecf23aa48671aa9f0fa7f5c91a18707678fd234cf4354f03,
  0x71c34ef15a4ed3f0729c9592b4f879b1c78be60e14a6
       ]) (by decide +kernel))
       (br 70
        (chk 7 3 2 2 4 13 (p512 [
  0x3d75fe22b474ccff498c140cbf61c346090d2b50a24e2a434931f4c18284993a277a8c326e06711390eb3fd5a27ad8f138c7aa9282bfc7f9c50d8187a9ecfea7,
  0xf4ef3e8f956cc477d24248fe81c1431cb918ee31fe4999f5b138ef3ccff123412749930cfe26ccf30cff81bd4778c7454f631c7e9ecbf9981ee670740d9e0ee6,
  0x38cfd07f899deb914a3f62a14a8ab
        ]) (by decide +kernel))
        (br 56
         (chk 7 3 2 1 4 16 (p512 [
  0x7288429aa516984fa160a6f17e71a263d4909827c99cc28689f105869eab713ac75c90d0c239a72ff13ae31eaf33bcb414ef53e8869ead53f84cb544fa160679,
  0x790331d496987abbd3531c7f126d32744f8d2835c87d16e33a0d9e18286a064dab48520cee5111d7a9fa2744ec34fd69886cad3b10d4ecd486885070515a33c7,
  0x3fcc28a9d4450ea8a89d98b4c1b53e5d8d53d48e4
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 15 (p512 [
  0x91645d7a94e1d57210653c34b94285ccb2f55282143bbd5070d4e90d04fc1cff86a56bf04d8f9ac96f334260e7f93381a0c29c9f868857c8a72449f819e4facf,
  0x8e5fbc4f63d4b931c5ca9485136ef2b43d49b818d24355eb71322e50d578b94795aff378f33fc51056bd4d5a3869305febf14a779bc959aa3694a79499dc4f89,
  0x7a9725b9e5e62fd3520cf11361e54ab91c62fc837a9733117e41ab5fe1e4830a1bfe5a95869cb47998a66b7868215c6ff2bc38dff1313a7c8e353dfed33cc539,
  0x8ceef3f92316e3d5e691a0c4acaed320e41d3e4d9e448d06698f27f81ae410e0e246831e53641cb9578f12b5030bf1e5fb313d62615a77a0c8eb4c27bd423c59,
  0xabf1bc6a93a6977818d6c9313a499e26910a4eb1c34a523fe5b4706983b0c98ae2a491bad8429a5de69cce1a2b49d30c90a9f0715a4d93b131073a8f2f505749,
  0xbc83305ea7f0fd434a216c7d7883a88a9b2447341c0d5a61106838e3525073e8fd988c74782b8be9327c38cf52da74d241c0454a4993ac70e37a94f83c86b60f,
  0xd3e8b3316a890b54415245b10d7f93209cc13cd2616b7fa7c6753bd50a1827907d3cbd54a1c67fa622468ed2531bfc8453c3486a3a29452c11e226c7d3a8bf1,
  0x521a43d4df414b5062ba96a3a7d2b57e106699f62a129229f4f33108f3ccf22dcb6418f11e4832e85385475608909f43a96429c9f40cfa1d46d2cc3427c931b5,
  0x41ced333e91f1d186aacd4a6b53150ff3e8f32d0aed542717ec11aa7f293033eab475840cb67d7ea
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 137
     (br 82
      (chk 8 4 3 2 4 15 (p512 [
  0x5206a3a66b94b8eeb70c746cf9a08f629c959edfe1527b3e52638c8da56ff46c141e42f10d6e3fc46c84c7538a72dcee1f22de752e0fc7c9ca849ec53bfd8323,
  0x42468ff2388d284be5d182793da9c51d727c8a11ecf979a3c6bade7d8e3174793ae8e1bc909f2549ec3ca35e69727699896bd5291eb21309474cd7222b213c8f,
  0xf22e8f2485fe931825d926798f51dcd3284ba574bb5b42998230bd45c97695c84f2c71fa7a87e9e4a13ee762b4c651cff235e61aa9ac84719fef54984eb24a11,
  0x1211
      ]) (by decide +kernel))
      (br 78
       (chk 7 3 2 2 5 11 (p512 [
  0x225681addd68f11a5c9262256ec711a4d5723947709e82ae4a389e9daa52629cc30b9279f72105e47aa45cb1de641c349827b142f391845194c51e64f4156e97,
  0x1072e45697239521839829311d868bba82d35c8d320f031a664c8469c34eeb726a48cff86864adcd53b87b355f61edca46a9c435033c56e6197229d8
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 17 (p512 [
  0x35485698e9b2a463a1a758f52b60662ae56e9705da849b469ca35cbf12f233cc6bbfd5a1fed721a977d8ad20e6bc6c8f31c56bfd6e1fe7d9aead0d756adcee99,
  0x4272ae5862de7a9c6ad28472b2472b0c569728d798e33acf30f63a8dead1caa107b2ba9e4628ee54e45f8ba8d0d7569863aa4c648ea4695af311a728a74e4d32,
  0x34e623eadc396f2d715a469ca95afc3c56e469ae2b57f2183aa4509921794e29cc72860e35df63c4a12e4e527294a6a6397250b8c389eafb3ae8e24286881435,
  0xa2b214987b0a6ad1f2b714e6496e8f798f321a4355ab72fdd651c5697e0cd512b4bf3d88d35502a70bb348a652cf31aa61538f12fcfe1ab211fceeb7918f508e,
  0xa845391564902414d72fd1a11a72b5d4761880ce5334a430c843f4d51fa7b3e50a3acc45ca1a4acd32e50a34cfb155b8c929cb716e6bbe4649ea71c547d88d7c,
  0xb4887584178add36ad17e72a56af8f24359217656be503126469734121afb11a869f6a77f88d08d63aecad2e4e5126797987198e533247f17ea79188f2fd0d61,
  0xe2931e26491af31e6e30c95bc343d96e2dc8d3f983231ea3f4f57c8fd81a1aff538e54d4f93150d16e468d74d44f38d7c2dca79192635cb79d8bf3c5ff2b11a5,
  0x629fe8d12962992719e31d1c67ea870d498108fe5d245aaa720ebbaae718f13e4eb3256e4a4b943464addae325e61f260afcd71f70d7f8d53d4fd0a63ee524ad,
  0x234bf103628794145fbd47abf68e41c713249199adc455fe7995f6289cb148d489121ed8218a649ea7d01387c5f
       ]) (by decide +kernel))
      )
     )
     (br 130
      (chk 9 6 4 3 4 18 (p512 [
  0x392e25cf96bd767630d23236c71dc9db4cb733c2ecb7a8a93033028dc1e660d3a89f31d242286ff27c9346ceca1cad4e11bbb9f33313a62a46a729a6bb0e6b0d,
  0x1dc646ce33fc7fb5446df29a98e5d13e7c9ca798092b31c2154b4ce568ad0449c75230f1959f246ce60ea10eb4ac58d23a3a875d286c39688d2dc298de728d36,
  0x990fa9d282f5292a092b394fab90b5b0e56a3a46c5998f9080abf41456c69ccad1b29f23115bdab7330c7aaa025c8b76bd2677071fe3feb68a8ff9d98630cff3,
  0x10f95b92b3c4b7406767592330c63cadc64ac4f4f8789c73924661cd4789c72b81b14b296330e829194f34c71a968dd1ccf48ca4a568da9ec39c91b2aa3ea94,
  0x55223c47a5cc72dd326b935648f92b60faff4f9ae7cd3c38e8e9d943958d78dd04549ca7ca3491ccd4a5047325ca91354ad1ba093e46906b91234b96e6bb0d3b,
  0xb98e831c66b8d7528b747a5d3a2fc792067fd0c4f863549645d9f4d70924288e6b8ba164f2a546bd4394fa46824bd45f9ca7ca345354b1bd1a5d0e3468fa8da1,
  0x9c5ba64b92a50a29c973e54d0ee853e8c72e48dbe43fd3b3097267a7c638b7224a74cc8f308ff2dcee5c9ed4a4ecff35c6b9dcb925691912246b72e4caf10ee6,
  0xc73c4d31cd152bc31eaa1dcc73eb8d33132958af2e51e2c8755488ea
      ]) (by decide +kernel))
      (br 60
       (chk 9 3 2 1 5 15 (p512 [
  0xfae4bb1aa5d9f41bd2e1b98e714f89b1aa728d53fe2b6d0ffb683ec55822e4f5818b98c8933245b62c854a394695b4869eabb21aaf1ea629cb211ca7aafd4e8d,
  0xaebd46536c643acf95b9472e526c590a94a58c33ccff1bc717a90d165fa0f5919e67f97e7ea6c7f986628c10d8c5759c46a92e6297e77578f51ea206d516cf52,
  0xc746c4d8ff41a626d22a8da565398efd7a8414ad291133127c2d9827abe5091725d983113e8b7454b693e9896d36ae42c8b67281dc97969045b368bb3ebd4a68,
  0x29de629cfa2dc5d2bc7d618b73eca712e60c347d1b5262245c9922e5869b21a9924ca790b1428436ae6da32aaa2836d3f45d8085c9f66d6287fa5315354e58c8,
  0xe638ba3ea84b76a8354c3a58f649ae4a7564c97ea1410ac30753f5029f5c922648499024f8fac1538974c83f8ee47a649157bd44c86d2d691d0c4bb556e1426d,
  0xa578ba3e51931c7d1fd7ea10ca1c4aea66af8690d50a642dc4092d434ea4ecfa9f5c86d1f4454da3e8febf50932304a153b94499028c9724f9924c9231f54217,
  0x2568da769a87d9097e9f0f
       ]) (by decide +kernel))
       (br 95
        (chk 9 5 3 3 6 21 (p512 [
  0x72ba719dc7a8b77e9aa4c4b7a1a9dfe152a71ca54ccc29e1a54a12ff152eb6787f8e57589e7b08d72b3d421ea8538ce50f55495e4c8a9719a47f1f257bad8723,
  0xd32b46d19838fe434c92e5d6c308e0be57bf4ebbb8649326913c71bac7e3ac7f56cad8eb3f5153d4fea91aa869d6a715a990855c9fa4ca6d6e22a7ad6cbb38c6,
  0x3be6a9f1cacf0fb4999eb7afe454c71f6a72a90731de30d9d8aac048da3294a2a8ebbc94cac6abc43bcf19d93694c356f33089a389f2334708d86ccd2e2223f4,
  0xceccf0c76a95aff0e60da8e6989f0750a4c2f89b58ed6434bbcd43bbbcd322307498498f73541d2b3959e25c6389caaa527798f4720e2051b3ecf572907778fb,
  0xc3d5a67dc645315a428633f5eac116b51d194750d56992910a68c8f545582ff16dadb0e06e323ed928d5381b9fe1fe1a7dab5321e31d46c4120225dde568a77d,
  0x7adcda4ac98bd4fd1f30d7884656f3b46cd338e3a1f33b51cd3276fb27709838b71f66998f3b18e6796e3703eae56e4692260bfc3ed3ba397c2fc1d3e2dc7189,
  0xec6a9523f95a83069839fe739584c4d2ef09d2b11d46d2b354d30d21a395d719a1adc71a32139470f67cadc823e5734c4d32247f9a67725ce3a48ff0dd3b1fe7,
  0x760c7471364c8f64f972c71dc868c795a2aa77f86aa9c4b9357e9eafb1dc833ad9f43252398eb41cd54a45ccd398c8417bbc29da667c367641cffa5a3653c53c,
  0xeb23675b8c7598e83a0c1aa86a22a721abb69cec06ce3a389f13ed31ec73638ee1934d3f49592b4f8f6e353bfc395524d89f41b3c26af5a79d6779f6354c720e
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 21 (p512 [
  0xd88342902216ca1828334d3a8ac645c85777a0e2750710823164de6b8d78ca5d4a25c2a5924a52e7d0694b8de6496e9b0fe3c5195c9c43790225d526ba0d864f,
  0xd446d6ec519e819fe69b5ca098a6bc1c276ad305ea62bec574bb918972de8650d3e1dd2627cd57fc35321aacf3bcf327c29c5369ed79d8b791b4c35ddec91fe8,
  0x649827d2a472a0438e3a41c862b5f22ea142155b191aa8cc542b4fa3ec97428777fc343e8ad3056741cc6f50fa4ed2e699ea324cf2e4ca9d1d6a1b152616e4bb,
  0x4e9072624ae0e8cb543ed5a5d98267972f50b725c7d56cb43e973150d39d9ff0d1062e4fb799a6e51727a99e3fdf610dca4ecff86a7481b153e3942b69734d5a,
  0x217457568533cd52b72626b9c68ca1ac906e3ad526b9ed2e314e53cc18dea86bc4d316e549118ea04649ca699ec2de0671a76324cf918b779a5c16cd35b98ad5,
  0xd8b2d586a92a911220caf1c5324993a548fac30ad23a86bc56e2e59e0f93899242912b733d4e2e4a19e6355a6b71f4cf26ac95481fe46a1adccf3d854b546f17,
  0xd8ad1933115a8e93a8d86a647a8f518e8da52b71ea62a8e9aa4cffa08ad0faf5164c546846e5a46bd430933317c87d2dc8929eff4a5318a853465aaa522a6a85,
  0xc52b592129308caad5ba5c5ac63305266487d9927b3148d538e51dc3ba82f1206d315a34a5d6e9d07f99ed77a8b7a36b724c8d6285691abb5ae622b4af394c57,
  0xd31a6789948d06546541224c95698a408394f51554b308b264a06ad3151a428c53fd0d50df6a71d6314ad29c394f556bcd1a5b4eb51c650d556a9d263d59e434,
  0xfb16e
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_9 : ClosedState 218 (0x2000000000000000000008000011020000000000000000000000000, 0x8408000000e000000000200000000000000000) :=
  (br 153
   (br 154
    (br 145
     (chk 6 3 2 1 4 11 (p512 [
  0x7538f96bd542ab0338dfa8dc34aaa9ef50fd59e1a7719a30e9a8697e8da734929a9c8c30ee63afc79719ae81c044b9499c91f525e61aa95334b392e66a6cdeef,
  0x63a0633cc
     ]) (by decide +kernel))
     (br 95
      (chk 6 3 2 1 4 12 (p512 [
  0x115304d338c60aac4f94d69a2aa709319d2e55bec4b51ba69821de53d1f6a8fb29d634d1dec14fa2a55cec7a97751e9a8ab0c5d8b94b85f2ec934f896c3552cf
      ]) (by decide +kernel))
      (br 102
       (chk 6 4 2 1 3 10 (p512 [
  0x3033e49398af30f95a6aa50c6fa390d9dbbc4350977877d35e36d17124f1f798ef44e8e24eef9d8a9bb97581d249d9e3190f324eaf3b849d1d4e2252e2be76fb,
  0x554a6bc4869e
       ]) (by decide +kernel))
       (chk 9 4 3 2 5 21 (p512 [
  0x38774d869d555b0d28682d2478a3b190fb7e8d733d27a6bd54e44d1f464869ea7898e49b5c57bec4197556526ef9d8f912af5182e323e18295538a74dc0d86b1,
  0x7977d1d262b50d21af123a8abbc35d1d4b6862b5474b69a8dbd5323f4cf848cf0f52b59ed724c9f49c4b48d8eea549d3e67957477d8fd0e37e9aaad0c133ebea,
  0x96bd433d2d7a9cb4923e7a8956b9294564eb924e539ae71c06b229d671557e94d8fa567aa1b0382b0c639ae34ce3a38435033c69a8db5d9e40c779a671d1d3e0,
  0xbe67705081cadae8c94335dea1f267bf4f33d6ce21a9733c94ce4d509395a32d70c1b3a56e31ae1aefd4b94271ae6263d519172679aa29d47a5c0c4fb8cf2236,
  0xd7ab3e2614e63d7c729fb292031529ab5c9e96354f91fb131aef5404a5bec49d2a609aeef9dd645051538cd312d71aaaa1a0629e1a9f2ce93a3853cad9e53c86,
  0xfbbcf214e4bc0ca49eaf92924daa52b1ea6a8a74e9823ed5e951478c936959e59f4b15a5c8fb0f92b63f5538dfa46dea8a91b50cd51f21f27dbf4d55b55a4d92,
  0xaa86435ea2e503958ef2baa545486b06324ecd71aea3a76ab899034ec953ccf91f68189da0a9c8891979b1c8c9f6af29e5a4c18c8f38a93695a7c3693a25d274,
  0x35c977d90359c9b53d0d9e3ed432528092e7ea9444b046392f152068e9aab3b3cb3a4e8e1ae7ab1c7b24cfb9dc4c7e89da9f55525f67783f6aaa4ab54f93a228,
  0x21a69be527444aaa1b291297d9eaf31f6959ea93b3c304c57999f1f2daaaa92bbd1c62a1b152823ed03a19aa8d8934b4b29f34926cd546c7e8a7819f7391ae
       ]) (by decide +kernel))
      )
     )
    )
    (br 95
     (chk 8 4 2 2 4 16 (p512 [
  0x3bf489698e541d6329a4a60f3b252a190d3e9334777adc0f70734c7641a020832bcf707729515351b16ee53b8ab38d8e15c98a530742d1b51c8da0e86adddf23,
  0x370d7885261aa091b98c1ca4a3646dca29c9f86b4dea4c52d41c83c35117d98f41d2717b19cbb93a7d0b17641cbb31d2685d1ddf3b0e59592e4f9154ac77226a,
  0xc678956c72bb0b03cbc493b8eee8589567cac424ae46d92b594d3042b93e83408c725d262b34d29b2d464a0a624992d2bd331d22b2941e8eef1476984c99a56a,
  0x11b4b43c505a39a71d28e679477dca43b89b20ad34753e7d9564459e61b945c91d7a9
     ]) (by decide +kernel))
     (br 137
      (chk 8 3 2 2 4 16 (p512 [
  0x153a19c372ed52475594a5030334cf659505206cd1523f4ea43478d557542ab4339057ea029d1057ca94eeb71f269a0e0f94693b070de7284e6b9e2ab2dd8f3b,
  0x98b39265d94f1d4a5ae1f2f12e56f38d0d172b79e286d0d2e8dd7c1a68129976818d3558fd41d2607d31ccf034d8790965490267103b5c1d2e0ce869e22a8f24,
  0xee3d4cf4d8f65d8cf1fa3e50221a9496cbb26d530331c50ccfa39dd4e38c51ca3bf60686b0c1bd4781a1acf4b96730d271d1194a6061f2fd30ccf50d4e5d9364,
  0x30d2ba0a9c6aa36c719e7298e930acb0ccf81a1a970f5406721af773d507a091529c971e286cc4c7a3be4335f286a5a40d1b72ca46b98e35cc744902286a3b3c,
  0x12b26c95a2a4568e
      ]) (by decide +kernel))
      (br 102
       (chk 9 5 3 3 5 19 (p512 [
  0x8a2462b8e3a2bcfb4a8ef8c8989f28dc75051f3490aa5592729868b89435be1609cf3af83da3ab6ef131525e655b8c77c6451ddf0d1e646cab2bdf286bee5a77,
  0xdc9f618638fa9b9864e94f87818572d737778f922aafa3645652ef5b9091e4a694d14f29b5b0d1183cac838b77c975819073e42adc70182831ebdcdeaaad4c49,
  0x33bd0dae9074b693191294c5f24e45795b0740dfa5bca93ed0338c91a4f311867198e819de49ca61a27d298c88c98aef26294c3479b1c7c93f038aa54538734,
  0xca60e4e5e6435f646c8dc8d6b51d437790950d4d0f991a52225e6a51094364694b14a3bec63c165a20f0d81d248193940e3a36a5a16e49b551b2aa8ebc4fb869,
  0x398a865a66f7128f67778add3ce344477c0438d56add0cb6cdeba50ca1bbe1a2ce2b5017ca1a977dcb421b2347e0a949fa48d475bca92367ece446dfb3115b86,
  0xe49c6d1c69bc54f2404639df1d4e8f92831d3f637311f26a89d2d32328f2746e628a89bb2250c1ce340d4b3f481907aaa6255d1e530d28253c14d6f8756c8d8e,
  0x71a1d563a40499202506e279202aa9c7638a9291523cc56daef13a15eef4a66eb69f63f505446035d1373e62a4068294841e5282d556d4053b0318e5b89327dd,
  0x2b48d9fa94c1cfb202b88931522b4f99b9
       ]) (by decide +kernel))
       (br 88
        (chk 9 4 3 2 5 19 (p512 [
  0xdbedf28c85698ef919e57861574de6b9dc9d9a6829c69f8681947b7c87d63bd4719a705a48c70997ca92f5286c1a0a6ac35524dd0d14d85bd5413f452b8e572d,
  0xec9d92a81a82f5276aa93b46d4386d26ea20e94c34306071da58f52b51d13a29d8ea4a5686d0c77ce6bb190d72adea31cb386f638f34fbd431dea7e95b3113e8,
  0xa1d04ac8fd31e82957a8fd0a97e9df293d4f1868ef1eb1d0f22e6c669d747aa0efd2867ecac9da8f0d98c541ab554a61a435557a8f33d4ef8e95f23a86bbc9db,
  0xa1ac116e4d8a927d322a58694a76062dd271ae7abe4419aa50a1a2a50d2353b311224c9365bc8ddf1d07e9e34d95a3aae8c7778655757208d7c8ab2a55dacd34,
  0x4aabf479b46c783ea4cd76393ef57c83b42d0d078d34ee274f563b8c50dea3ab5eba1f291923274936bbd44ea6d52214f505da18f538e628f9674c61b51262b8,
  0x32bcaa9aaa931c2accf2dd0a48cb72a493556a233e6e2a3675568e7715e2756e49bbe1a1f249a549d1de57d9c4ad3693290c3126d733ea246d43789a60776bab,
  0xf9559de71c8c1774d7ca9295c6dea3bd2b3f5aa2dd2b52d471365b8bfab74db79526a8f535577231de526373b86cc4848529c7034adfa1a6849823da9c7ea6c9,
  0x2b2e4a97ece48290334d4d46ca693a8daa6465351b49e8e3ed6f24c83c154b9d94d416d70d2369b848eeaa5819559587cabaa55552b5b8a6a16f34ad473e53b0,
  0xd5046bd69a7ec142aa4aa84b9a689d7192329f
        ]) (by decide +kernel))
        (br 165
         (chk 9 4 2 2 5 18 (p512 [
  0xb51c86be479c553e45486be4e5274af918f53548322a94a32af06aa5d725052957c8c94a325e5195b6821ab4d274f686931435f2b70d58a9154661a72a7cf2ef,
  0xb63aa0a922871d7a8f55a5498694d2932349d1128f152770d83c14af99e41543444bbbf4f95b895504729e257dfa9cca5ae15f7783cac7aa2a354575791924f3,
  0xc72aca7cec60be4282a3b1e629dc9c2ce6b94b3153d4981c8dea3e50d22286a2a9f31c59e2af5578fb4a49ca82354b5a73655067688db4888c749d7632951515,
  0xa06fb1270d1038699e9b2cf4f21ac79487ebe4136a7bf4f34b8976794153c0c799e2c79187ca6d4f41cf321a838b979a3e7cb94628fd3cd4e12efd3cd72c18a8,
  0x6b96eab3c5378aa522949494d63b94f598be441e621aefd4665218f073ee76304fb41df21f30740d3f0d10341e9a4349f31e76888888bda9ce663b950d938b3,
  0x7da7c33cd7b39cc91a328892346511222912c8beaa22e6e29735cb698a8cadcda4650213188a828cc551f4f91994c0c9da063d51f2bb19729aa5362239652c7
         ]) (by decide +kernel))
         (chk 9 5 3 3 4 19 (p512 [
  0x729f31e82b924671a3f4909d95936b78194d09d718a9274c133dea72d4454be48f9238197667a868d91f46cf969d244da9225dc6a1cb4919f2729ea8dc1e1b05,
  0x86ba9829ba5633cc14ece46394e2ad4793a3b4148c47d5623e71aacbb4b89cbd51f445154f91f50d374ad4ec52827293a7ea3a2adc63c58aa109d306723c43ea,
  0xcad869da8e49dfb418385791553b0cc748dc631cf129b1f46d4728ee342c8daaa8fb4c91a5659d1f699f267cb43c4e346e9aa395d3d6465f5239dce69250c7ca,
  0x2365934e55cac4f94e274a92e4bb256a73e8a931ce522a79aac0454541556031f69863a2220278daccf1e31195a734d54495afa7ebe41cb2b3c69a078dae9aaa,
  0x349948a1bd4728fa35c7d38dea94d344acf19885e5af4d7adb44a5827cbf47794d729ea25cd727dfab91fa4c4a0d0dea718f53c6562bcb977d762b5916749e56,
  0xc69e2e56783c0c1faad8f9caf90ab819def519e618cf729ae3d5df1b236859e32b14d95b1e6235483a5640cfb46cc6222aa91adafd4461226efd1faaab94469e,
  0xf4779fb39a3c542629cd55fa51cfd5461a2aafd2ef0d2aad54e83e5fb55252a4c355a262fd4e511ae87e94b312bb397a95553d0d8ac8c7a9f248c30c5c9e48d3,
  0xd6af87ed253761c347c9073f61a304f9728354e657c34e56790738d87471faae90794a22262add068629f314ad5529eef2bb438593950d9e21b315754121a7cb,
  0x1e75d425111caaabf41ead53c6629c885bf5f32b11172c7c56aba20ea7cc43eeeb497eca4549266a937546
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 125
    (br 150
     (chk 9 4 2 2 4 17 (p512 [
  0x64a1568f552be4434ad465a617747a1847d1d434ed269ba7e6a0ee5766e5dacef5336423f459cee5fc343bace3d9fa529aaf50f9354fd7a84e9dd2786a7d52b1,
  0x3c49ab4bf0f998a65491fe9da6b0d548ff286773bd1b2870d0c3b39df3757b345689ba374d4ecc393f477a86a9f27727cff09f4c5f25dd0c49daa7acee1a0bf1,
  0x6a2a48d9869f18e3f470de27537859377989717e4b8974dcff3fab45697eab7c87cbfd3b8690d1328691262d54295f288a33471df1f9a861a5c3ccc34bcde421,
  0x10b4fc9d7e89cec7c89750952558c10bb3fd264fab4a11aa72c9c1d4a1499027321a72a5c398ceab0e669aa4b218b4fa5c5dabb753168695550eba5dd9c56aa6,
  0x4851b0bf3fef713109b3a4e1ca4fdbca6b3c86c264279a262d67fd9cbf4866b430a99a9ca61855cd4ff24ce5b38f333cff4a511909df370f52baa8d0d119b9ae,
  0x30c4d6c6859ff27
     ]) (by decide +kernel))
     (br 155
      (chk 9 3 2 2 4 17 (p512 [
  0x70ff24d4a7cd3d63352627e9313fd3b8689da930d23f032772153853b144ecf34252e7f8ab24d4ead0ef29cff56942a489762a2477a8f4f9a8a19dcc33bd5ecd,
  0xa2a1d764213efd65c8fa52286a8c34fd89ab4b38fd32626773d521679474c527484679ae35d2649cff4f98b1fcd324d4e16522ad17744f06b39434851b679fe7,
  0x899877b22303a5879a9662a55de2c71f5451b2a230e36a7d2d3e314629dc3f6528f8f32acff89ab4a8bd6ce4c44fbd47aceceb3fc9db148d872ab56d98a7498a,
  0x1f2c3a084fa86bfad76d9d8cf15b3b46cff86827deabc972a484b326daf313f3b4343bca5ca1f2a0ab65068656672f5aec84a1a0630c4994f8f2d77b286ff898,
  0x47eac55b1f17767a82a3a231b156206ab30cf5539297f8279566f6787f939949e693a9c8f3b88d9d6a4a530d49881a52e52870d21a7e9dcf54bc4c0774b93ef3,
  0xf59c7e8832ac52a96f94c5caad29a7f99e7ec3469a07074a8678d733c4aa9d5a33c933fcee41d5f0d0a6ab3653561a7ccc54958ca4989414452a212e556481bf,
  0xaaa6281bf50d0ef84a1b671fe9dd2c778e53543be974
      ]) (by decide +kernel))
      (br 157
       (chk 8 5 2 2 4 15 (p512 [
  0xe9fa86e1d3e6b92e58dde5ad4d5246b89347cf3778ab4fd6521938ef314b91727918334e9a88a8627cefbaafc7ea32a5a5227d4e93ac43cddecda3cd4989a713,
  0x597e1e4d72fdca14b4a97ee577ca41e4c92085cd26fa33cff12a729743bce649aac56b145398729d3e56ddf4386869b5d3149c7c8d39ca864ba7deb2132e1564,
  0x28e5599a536970d2d251e96e521a549ae46420ebf52e930d4f97329a79c64a6a134177a7327444b69f23e5e6698bf729fb1f14e5
       ]) (by decide +kernel))
       (br 156
        (chk 7 3 2 2 3 14 (p512 [
  0xa950f980a321ae6d46c9d6294724293a9c8ca3cb79e2977ac4c5352729d038cac4949475351f33d299abf446e028c8ef24e8f9deaf0aea38f652a751b9a9facd,
  0x2b49d1fe7cab233e6af51f281a5213b554666a1e6aca6b21243031fef90f9a39af1b7a94b2ba13f6b4ecd58
        ]) (by decide +kernel))
        (br 161
         (chk 7 4 2 1 4 11 (p512 [
  0x6c3a8e4861625de63cc7cd1d4135d4e40e22484ef938f514b93a270d7fcc4a3b0a5fa963ac72b5c9753c30d13396d2b1d1c3ae27018c827ebeb1d1cef8da4335,
  0x394909aa7a9fa8cd356951c6096752e9aff22
         ]) (by decide +kernel))
         (br 154
          (chk 9 4 3 2 5 19 (p512 [
  0x1121a6a558b1f0a94250d2be79aacff9394b90a2244c9d2d2a5987190ef8cd35754468e24e3cde2be903a7d8ca7c863ecd0679135d4ee4fa976d17e89d268f1b,
  0xf2967c858c9d51a6a23211013f55a2c489484bfb18b12fc5f962fd3948996344d7e40489d555b5149e8e1f2356c69f2424869b271636197e90a2697a78f924f2,
  0x2729d0d5742a2779894afd232aeac614f3155696a4949b3d3440c7cdcd8b98a937558d1c78951a5a9a58c6bd2e32899f2354e53e47ca9a58edaa4d9ca5bbe534,
  0x538893d421a7ea755a44d556d09d29daa49c652a12e4794f031fa79dd6260a986a92951e713b3898a27271fa62e1a728fd56ca46ac4458c98d2e9a89a23195f9,
  0x2f30bf989d6c3b59313ac3ccffa5a4c4b9635ad4b989d6a7c987fafc7992e52a62ad1a66190d3d66351a6c9c88a52939de27d762069f3bcbb52878b0d4127cbb,
  0x13e27d725795c444fdcbaf64fb3c81a9a8cb5cff0ef6bd7c29ed6888b14355a5257f670a5b397e8995111352e6
          ]) (by decide +kernel))
          (chk 8 5 3 3 6 18 (p512 [
  0xd9dcb1bbd7e12a54d1d4b15233cab51d2a3a9ff0d28ef915b1f21b1b236d514786bbd6228e51de6e546c3bbf626296729e74d42cf59091b162ef574fd4359b31,
  0xd4f9118190d778fd41d0d53879b94f952976504c32edea79a5861d2d5b20e549ca52df233e3e6328e46df285a229f2b6394f9a3e3c1690a699698c8ff3964e8,
  0x9e7212fc5fd1eaa53d192fd1ba4b9481bf6534123614a5595a54ca50b7e9e23f62211a61adb473e61a7a92913c9f0937f9870d15b034448f9868dbe43cd72ef1,
  0x498c33f50d1f275a4d19539030ee89a4cf34b8a72fd56e51ca2c5265d8735597eef13e4855958c6ad2dca5485c9ab4d779fa29f21859fe12677daca51272c68f,
  0x254a48f258bf44a97683a262ac89b057e47913162c1162795391352cb123d3a29cc130c4aa269d2ad2f0d2da41c589822ad9cb1b1e7786be4
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 132
     (br 74
      (chk 9 4 2 2 5 19 (p512 [
  0x36d33b21ae57589a9e74d0c59abad1212669992ff30cc5608ae99ab2cd4e5529414ec5ce86c6a96d50ee9dbad2e27ca0a9af38393b1554d6770d26acd42ddf19,
  0x3586a7c72883c9e1a62a4e7621b354a444a4c62bcc43497314e6434c55bd1fa18c749ced5612e0b2ad52d5616ef15650d5a485e61862b4af29daa29d8b3521a5,
  0xc526a7f9f30d12731d5e6ba0e4612938d2b53c35d6434c9314af294c724e9f4b848e764ecfd94c341bcd77e9e662d060ea12862864bab5ca2958a2b7552aa8d9,
  0xbe61a44c79cdca1a6e774edd63cc799870726aeb4fa5c3fd298690b434ff26f1b1698698b292571f7c87ecad1b19a7ec4d1f4a54a395050fd959ca8f9f3550fe,
  0x52b649be557557f8d338c3dca5212769a98e4f97ea70d37c9d63ae4294abcf24dd4364c341654a7e956156fd394f947d21a48cd628a19aa55cd4d741d3b18655,
  0x64d4a715e34d4f2324c9f2ff3b7593b1ae5be468d9a635cd34ed23aacd4b4a6e3ae77297c949545270a693257afc8393a422c4c1536522bc58a6c2aa9e4650c6,
  0x1cd79a83a9132b3947ca4735445fa2864c9062ccac7c9e7131fb1f5592b1fa79b94cd2f238d517ecd475c8692ad143534c135cd3123b7aa3559a8c1a49351967,
  0xfa29cb17f89abf4c53ad210fd95a3690cddc64863e305551e6cd4156d2747ca3f4148626274adbf4cd83d24909c65051124288cdc9d1e729728e312b445aa591,
  0x4149a9d61ff273071a9d123449d65394b5d0a571b34415
      ]) (by decide +kernel))
      (br 119
       (chk 9 4 2 2 5 17 (p512 [
  0xbcecab2be5baee73b189bc85274a44fa928ccd5e62575f2def3a1d2c195422427c86f57cca3ad555a2e649cec2b4bf9dabf43868ad2ae49d26a1aff3b9a94ab1,
  0x7e16b2ed5b5b90a5c9097135d5ba4a028916e1f55a5093b86be5263e53530460cb45b8baad2770d0e59da1686afd564ed413e4a0c2cc3cd4316932152d0c8685,
  0x55524f32aa8cb948ccd642a50f95b89712e993255a4761a4f8f90a14096f1d5a47ccb54d1714752179cd59a2b442c2d0d394b7add7e4d4e51cc49d3225b3b42d,
  0x5249bcd52d485e73b0e5316aa8c85fb94cda0a1a5352112624d3e7cc3432cb490a1ac59d8c513e79b347cafe6a7918e94a82a49e627cf9525199b89bbcd199a9,
  0xd0416bb7a5255cdde7351215b956156a10bc7f5f8b767c5ba16cd0fe85afc445075bdcd06284bda362797639ab493935a6a36cd12ebc98a5364e88c852626f55,
  0x335274ac7591d799494a44ba9a838975b95f556690b194e55fcdcaaa425f8314ee8fd5652938aaab4bf728859e6c596
       ]) (by decide +kernel))
       (br 140
        (chk 8 4 2 1 3 13 (p512 [
  0x92945283b4ed2cbf3c83ca9a23c9d315124b52750bfd9a17b4b5aaeb3cca1295623ac7fd6d1f0b742cff4292ebf21a21483275d6839e6b121633ac649b355a9f,
  0x4c66a42974e81e4d5a68f39dcb4aeb94bb98250cf334ede719ca80cd54ac72422750b4d5ca60a5a8e92144daa44caeb954b52a047f9825298a404c93557e42c8,
  0x93a6e95bfd1d1e69d93527679a750d908679d67992f358991d33cc32bb015fb948384d9e6c5449ca808e54885b97e589b4cd3fd4226a79d34c141c22c0460c
        ]) (by decide +kernel))
        (br 79
         (chk 8 2 1 1 3 13 (p512 [
  0xb38ca6a429da5aff86ab45f875b952ba08ff534bf9692719e93afd434b66b010b74ae824354931c588f293a4c7ca92f39d8fd4354d13b4992179d6c90b8e6f07,
  0xd14a7587fbf4c53ce6e3ac75b94f93163e3154d25ce53ae1a30d0d678ff47e4ea103e9094a56ceb958eb1fad350c90b8ccd19a7c9d7493163e27695a424ee5ae,
  0xc7adcdc974851f0ff9ba569692b394eb126cf9d8910e33ad62713366a3e58b0
         ]) (by decide +kernel))
         (br 128
          (chk 6 3 1 1 2 10 (p512 [
  0xff4ec6188da857e8584ad4a4ebf4e563d046398a9d82eda55b5347fc359a5fcb4429aa5f8aba27234ad433ba96287132fcd51a7274adca34d4d50d5f3fd8f35
          ]) (by decide +kernel))
          (chk 9 4 2 1 5 20 (p512 [
  0xccbf44d122fcf32dd2f6d3fd8e2dc8999a63d7c44c89a14bf7e8eb628a4c1d9a4b08541df2cf16252d1340c9c475d6e52563f57e2764e679622c58e66bfe1aa1,
  0xdc5fa5635e2644d8b1b728fd3943cd9b3526b1d1c7051d444dfaaea0e72a0a4ba743cd07668ab72866cd52d2c6262ace3829134ed2450626839f282b143ce263,
  0x3bd54679af2d29226f212feaae556a242960a5f96f2fd1db4b2a2476f2c4ff0752c46a4a51f8eab4a5aa8ad4758a5559e2268fa748f89e204ab5f98a4d4f289c,
  0x73ba89238f8f39489aa6f674bc4dcaad12389a0e7f91d5046ba3a4b9765798e44e6b7f7c91d3ccaf729073fce320ecd414ee4d4ff26af95289ad246697e334bf,
  0xdcdc31cec7ed060e8312341d4f50c669fad1957133ba5df2535233e4f34d426e4ed560e8fa6a4ee1a4f2aa3d8774b95646d0d49afc524c59a9499d9432ab3525,
  0x8bf6a226aeba68b72b6ff5452b3f6862bc2ecf67707bb499e334ee99155838ee85a4c19f2b6b9352947fc356d0fec5368869fcc1214eeab0636792917eeb868b,
  0x2e3accd414e329cef494c83ccc61e62093d32e5304591b47f9827c8ff3e5323e59a774289944cc7488ff3e5351e64d5f290d254ac52de2c55ba4a524ad370d25,
  0x79175d6829fe312b730c6698eff86872d05514b5a94ad350ff90a5a5d8ff274b7d4c344dd1d4eeaa868e3434bb1e7659a8eb969c41ae869cc729fdf231d8231d,
  0x3f4c70f299165aa729929114396a76a48b10e25895e790ee9775840a144a56266875408753058f557f9271fe773ac7f9d63ae26668853c9c66a9d11372a6a608,
  0x3caac839d66690a931f29b0ff3e7223e8773ac8341c973e4a72ace25249192b38ce2ff668af72a64c9304
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 97
      (br 74
       (br 140
        (chk 6 5 3 3 4 15 (p512 [
  0x3acc15798c4ea7c8a9ca0cd236ae93ca4b94dc9a97290a5dd639446ae5ab0326e455e70715d7298a5f99a83c448a9cb0b20640d31262f342d3a2bd1a40e1af5
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 20 (p512 [
  0xe2349f2423cc8f4323dea654f54152313595a4291a86baa36eb8684351582a8e88cdc8da47392da90a927ad060e454799f2c517b59dfa90d2467a46aec3652af,
  0x567226a85b5c9f41e3623655b5d070c12a4de3d8fd45606970febf098a570d6093a35cf2a791bd4292fd316560c6f352d2314f2b1e63f5054d69238d4295a7e3,
  0x40ceb98a6f0d1e68197e9f4bc1c798d5072a1acab5ce62a4a73f9c6852e429cfe9f14e81c1e561e47d1ae3ea0e4d6629d26f0d0f33f9528d908e33f53113b214,
  0x6a23ad8228ea0a6e829cc8138cf26f24e3e6561e417902fdaf9314e5d67b538c94d8a9274bf46ceb4986f11198a72eb4f87cc15032071524648ca929e06fd206,
  0xb917253a24fd4ac27a6e0613ca71fc97798f33e4bf758798ff1f4aceb71881bf45349746dd70514ef986a7c3c8fd1d681d4505274c9222409e43cce63e4eb15,
  0x4d4b9ac9c38e274123ea8a627cce46bc6c71a1681aba20d1aa0ca438cf67c8d72fcfe81cae92fd09ba928949c3fd3d438f87913e262a4a1a6c6aa2a7ec0d2ef3,
  0x4c9b1068d9264eaa42bac46b95f869c6a73f85b5298fc0d433948182532381c7d3629a265fcc453e067ca844a5c611a9b81a870d4b90350d6715653d4246cc44,
  0xa9236a125c82b5c9b86be42a4cf95872aaa6a98b4d335f298c2c3c93a48d2ee30575399e2ac53ce3378633da9cbf20cb612655cac454f950a62a733c8aafce62,
  0x95a4e35446a1b159490512b86a0b4d9193788853cac5ca428691f1f75c0c4d9314ad29a68a92523552b1f4811763f4d3360618d2b25c897585fa9d4720c49a36,
  0xa88c74346d734ac50549
        ]) (by decide +kernel))
       )
       (br 79
        (chk 9 3 2 1 4 17 (p512 [
  0x36d288a4ecd1528694e7ac1419c9782ae48299a93aae88cde061d7032d6e313781a86f5172629ca9699b199093744488c7c5c9ea2752d3ca4e66c8490d2de735,
  0x589c87f5ca32f13f4829fb03296eb88cac78b2a8886746d5f82895cc51b4557e3d5054052e3e41e53b0119a3895e5fc3436886c153a6aae45f99b19759194ac4,
  0x3207113cd218cc9c75a1a325c65063e21a43602eb40d1f38ebe57c75a4d9e46cf14dc67abd0d27278a6f0321a4050d66badf22acc12bd272f6669f26797f378,
  0x99a4dc7c88a4266c660640e1b371ca236bf759c6669e63e4f51aa505eaf321719909433e61b2d121799fa5f9037585cbad03809438686326262c8481c360e3c5,
  0x903a3c2c1ca79a597f111214069619af341482a02f9a186693b218f80de4282e048f8dce43d6424759a3cd15718bf67890b347c86f57a931b839153d50529690,
  0x11b296a187adad7f21395031e23c60686a367eb3450e42a5bcc2fce55498a508f22a49966be490
        ]) (by decide +kernel))
        (br 149
         (chk 9 4 2 2 5 15 (p512 [
  0xb8d54de0e6b9d64c61b4d2067586f2fca18d9219bd05f253d4b4de223ad1f296a1c364621b6b314819f27597e90b9486a922851398972a91ca75a929ca0652b7,
  0x7e3ca041cd5231b8d4e11554b8e4e1ea75b8c7ab94f94366e334c52aa809eaa914f0d83abc8f8afbad6b3d48f94f03549212e51521b017292d4e44b543594349,
  0x949aa670d57c9ca13479274f14a5d75f22219e869ca6e435373566b836790d1ea86c847c9e4bf17e819d61fc67af99e1fab1544dea991a9c395d67188fa02a91,
  0x23ea91629326d7f070b1314e63d4e53148d819c635490b07631533783905283074d47e9054d5d683c3458a26f10989cceb9a902e316b7c9fa2a5c62060f29af8,
  0x64e4a51b6b9274183e5aea9498a94db3c7584199ea93964ebf2728887358ed61f2b139616222932ac58c2d6bc197e1525cb5d9e2fdd7370a9204e6678674d906,
  0x54a4c7926a7ad442a4f9728f19a9fb290a93fa3f1b13a90a0a7e94b8dc345ca323c
         ]) (by decide +kernel))
         (br 64
          (chk 8 3 2 1 5 16 (p512 [
  0x26a78195e9d9a8508d581cd490a3232972e509d9aa9a859f28dbd66e284b397ee544e5a790af629563f5015492340446d524e8bf50bac9bc1e1a26e86ade06cd,
  0x952d5c85d13c2766a6ac0e320bb3748d2d20f2986c847ca0e7889193c6342d077a8a93e5cabf1552428cd0dca7c8d510a5f8c5369ab4d080c4cf5819f2fd14e2,
  0x972859e1eacf465723d49d2e519119559725d60cd486a0e6ba97231f2105ca86ca4869e672cb44d5e2655f2969ca24667952f1038a766b5523479cb5ea1528d3,
  0x305470f18ea36f915617519434c681cdd271fa798a923eab2851b7c89d13a
          ]) (by decide +kernel))
          (br 129
           (chk 9 3 2 2 6 16 (p512 [
  0x8d1d1e51d39444f32724e68e79d749ca8e79d04899e6bbd3cfe10a44aa43cd4e152b75f52e6f23e898ca3d6824869e7f0cda6a221b5e68fc191f1eab13361737,
  0x68a5a53132c553390823c8b707cce1f883c4d050fd2e3e4e520a975dc558fc214895487ce61e4549ca485e6a708d1e4e5a39418fa5cde5bdae2c4cd1e67c9ca8,
  0xd723ca75884ebd50120286a6c4e936b91fa1e29d8299aa10f582a2666a25533519eba9823143d62658ae449e2658bc47a87aae4f18996244d7d82a745c96ed53,
  0xc4dca44cb11155392f0716266a6d532920a8991f40513434da17d7f47d19678c510189a0ae55394b164d72266788691334a5d3a44d366d5c9132acf929d42464,
  0x99a3f44baadf258a3c509153d4cd2c4da3f515549727293140466aa2828eb4c5073553aa93964e172909e48fadc4ea4258aa45bb9647410d55098a47d1928e6a,
  0x2ac75314f50c5789ea588c53d489559b478aa23d4cd4eaa489b9452d234e98272a4f0d12e25d364551244dca54ae4888fd89
           ]) (by decide +kernel))
           (chk 9 3 2 2 3 16 (p512 [
  0xcb147589e6a9e63cdcab926e5585391296aacaf729724687d0c65fa3483ae4d754bd64213772bacf5354fd04f91a26b5b8c3e663071ca31ae64d52371d0e1b67,
  0x72bf1367a92935e2647e0a5f93dca22482a2743252b1c8c3952725e263e5138fbcc89ac63f6860ee46e30a94e85cafe3e4150171bae6a394a91ca89063224af7,
  0xe5c798c5897e6792e308b1758b1398f3578a13144cbd49e5ad5752c1fe26a59bc5a5e6315d74728e75d0cc62fca198c949547aabd511af2d40552226d73cceb1,
  0x507759fb0d0d7446ee759073ae8f3114257bcc829e690a249ac04235e686a0a14e5fcc66af50cea39ae8d95635d7751cf39888cbcceb938a5a263f952f34166e,
  0x64e8691335e96a9282c18f35cc3d5e68da72c5ae6a93968e89872c4d4758e4e29ca3dcceba595714f0730641f0ea0c6c83a32eb236e32334b9b8e31074e85bc1,
  0x98d2d0d41c48c4c62a842c942838f94854941d6d1f34f8d8a78e683a7
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 83
       (br 145
        (br 160
         (chk 8 3 2 2 5 14 (p512 [
  0x9b1c776285fbe5eb3526aa6a529092b41d154a4f9509035c52b44c788fa52b54cd9894d19b3562a92574f94d53124214f7f9576f989ae83a9303121adcadea95,
  0xecacaa97e5f55d559fef51621213bdbd014e5ea554f58e8f54062a2ac9d29b1f4ad9b0324e3b854b8d1f1f23bab662295032a4d5456021bca93e542336921fe7,
  0xf92ba83a8444c89be5fa8ecc426d798aa3ac51fec29c63355d1e4bf7cc041f331405fa8ea42629dc63d2454931284aaaa4f97
         ]) (by decide +kernel))
         (br 59
          (chk 8 3 2 2 5 15 (p512 [
  0x47e8fd8387ea0b13a18839f2fd5243549d98a72f53e84c95f4d525471474a5aa58d761a9523a40cff7a947525431e61a405434acff11d9cd2535828f941d2ac5,
  0x254d1aab1988f940c1e4b1a6cc52baec34548fd898f953d5a1f305809013f4ff1ab314ae1b4309e2e8f22157e58901524ada18a4ab50111280aa5032c94d86cd,
  0x89a25fa40d213e45897e7d7a889bc4e335489b1e3b3106798a723d498ac60617e89cc53954ab49c80675d3ece60a51d7f010b11fe7c9f5ea0c79c9f60b491075,
  0x2f3391132fc
          ]) (by decide +kernel))
          (chk 9 4 3 2 4 17 (p512 [
  0x990d7887b185277f9fc90a1a9a8a948460cae9eae93557bd5621a64f1ae69cac95a6b0315af5149868a8cc555455fa135b19d6a1d9c7ecad5a3f607794e5f295,
  0xec517e3ebd47a9fe7e9a6545314a4d3aec35aa38c7e9493e91b2b40c435e263086ab0ce48a2a8691a9b1131e282954a4d3ca8d750a52455549ec18daa328d57,
  0x9a574f54a44c50d37b1d622c4fd23a9d2b47a9272c66a3fe574f54c0ca498a719ea7f9796386497e7195a34e575d86a064e5292b42f29a92eaeb1dfa88cc48fa,
  0xebb3910d313017fa0e719ec3fcd346abe9b63cac7ca3a474ad23aaaa76423c90d4c4f921b05262c5d2c5271282caeba4752b4d44766a81a78559fe3790daeb1d,
  0x5f2a790d29b312033913a6aaab5d20b4f20a38e9ecd1aa66aba58cd46a99b151317fa0efd1494c521ad91380a2af5548d52c45334ce3404469a644bf5071aa2b,
  0x510a509133598935476924d4c7808c741d314d44ebf46a95a8289b699054ed761a2bcd315e4ed74b7a0234c9d988d32be73677aaa4b8a86bca6a35d073fcf120,
  0x74b9211e4cd44cc49ca6b0137b1c4b9368fa0e20e6f5087fb56023d431d8a7ac74489827d3f5f249d3b1ff794d61a8111fb38f33f4f929f1f41d42474909f2d,
  0xfa1fed53f4c12744690a4ed761a1e4bf8095f34cfd474839c67b51c50e1a3166262602ff4d95f142f353c719ed2e53ca1224fd26b0d27286a9f0720e46879509,
  0x4e5514d47fd0c69d1c9ade43354a7f8bf234
          ]) (by decide +kernel))
         )
        )
        (br 59
         (chk 9 5 3 3 5 20 (p512 [
  0xf1fe7597986cd59a26eb5d1cff26a95c344f95f4ae1b43828a6a0aff242828f99ba4e95bac3e59b434981747990cd4e51194acd57f92e759270d127074a9e6c5,
  0x4e9b89d23ae5548ffafa576ba1893bfccf51c57e574d256a18b3a4e8e40d434652b6791d4ad274fdae6b0d086a22ff4747aa3ab727e06436863ac7893e55c34f,
  0xff58cf92ce35626b18b4b8eb76b2d640dff279895f5ac81bfcf9958cf157898e6eb34c82c0c819d62a8eb2bd6b37bfe6e3accf3e583262c6bfd5f20b2b16e3fe,
  0xc782a62ff20b113e8fd0d538cab95c14d4a4f13a1c044adaa147669631d81842b546697f1d4f93515a46c4c792fdcb1922649ab6b18ab7194d3fcfd3e55bae8,
  0xa3acb5c0dcb310ff33cf37ea423f64e8287ccc5213ea5627431d61fb353fe264459a44c88a7249d2215552cd10a19b3152974529c6415fe55a34b24ac9599f05,
  0x34fb314a8ff30467c752b242a7aaa9591d3fd2ba4ce52714f4de3a93afb057ac4c93a4219a354846a99a529f6624d4af952a8c752709bbf50a6147c9faad9a9a,
  0xaa31cc13e66f1d14a274d5296d666aea334b23e57540d5b352f22b66a57652274c13263ae5989394a5210aa8f4797e8d33551a4e99a234d5788a0bfc933cce53,
  0x69cadea3cc9f40d273fd2b0d590921799217fa5731719f48e99a728bf3f47ca071d1fb353feaa3f481c748ea524e9e27fd24fa504b7a8ed528ea0a945699e5b9,
  0x2c4fd336aa3f466962d51faa539662828b119e7298e669ab314a90520b21242b747441e428ea7ccf0979b91aa38f21fa8d588c12c52af30ff33c7fd460631d26,
  0x335472c52b0d53e51daa992324ba3d4f210a6ab8d7e081a14a94697e484f293bd5621cce366849de6e53f4cf4a8b13f4cd26e789aa8919a90b8cb3311ca
         ]) (by decide +kernel))
         (br 64
          (chk 9 4 3 2 5 19 (p512 [
  0x6aa90b943ca264abd51a1aaff2524a89ade55db289abacbb4f9216ad2e1a39481bac72a069728ec18e9011fe789cb0d47434d4b86bd4a6a3a86a0e78b557f19,
  0x147589d7f9f27e9524acf962d761a15e8d1ecf923a8694b1321a7e9e4bf50ca418ad527cf50e53d6ca4f9e4574cf7a8b7315aa4d5cb211ca7a9ab134e8314af4,
  0xbf9d84d9136ac355d226fd0f26aa766a1c72b20a5fcd6225a43fe569ac1673011f2274194c9236271d2faaeb958a41d1d44c6493a7ed244a964a89ca41ce2a4b,
  0xd1a7cd2423f3bbda8eb3c7469a7c3adff039b87340cff38c39a7693dae8629a679d73b52c9dd0e562a32b49c5f8bf8e8f59392759d4b4753e4eccf95dae6b0d0,
  0xe49c86724dc3fc7fd7e0a35ceb9d93772c865613e6aa742ac16a4e271d9a8a53c490a0a52a3449a5e22c5126898c15350724e7fabb8f3188fb4d3e414ff41c18,
  0xa44d4b2caadc144e9fb350e34dcaf8297f1da4a8483a86818ab354a4cde26226a4a868fced032067fcdc4dbaca3c1e4231cf93048191d4ee2683c1419d6e50d3,
  0x94f920a8d1a6a5a071d6b9951747ece46a91a3e6271d478411fe4893ab7272276424ab04ae91352ce38eafcfaf51957e86ac14f947c3f4f957a56723c4bf3e63,
  0x13547d212724ebf44c982268cf3e4a5ae9390a51e6427ed
          ]) (by decide +kernel))
          (br 60
           (br 79
            (chk 7 3 2 2 4 16 (p512 [
  0xb0d1e67199a4aa0f110f54699a7290a3347f2ad4238d4b0112b1757f9e335669ea7295741c78a0f6b2355d86c643d8f51aa1a435016488ca02e541483c356e9d,
  0x497e25731257157e8a54851af51fe908b1335219893150b8c336627a879cc505639c7071f27f893d353b3e66212a72c14ff9092b1eb271d6cf18b7ede66a2ed1,
  0x29b1524f050a12fcb17e91a5299b3106324d626
            ]) (by decide +kernel))
            (chk 9 4 3 2 5 17 (p512 [
  0x1a76ab0bf9da4c528c6b713150d1355bccf64c4f9324bf3040aea0cc4cf55a7462d366a3ccfd0a598be424cf36297e8d2322fcae7b18a23de6466067ed0652e5,
  0x45fa3521626224ed5d4442eb3b4858a5fa36323f53b3e51546428ebec9de74b156bf0f93cd564656f211015b9830511a7ea563f433414f918a8d63a4e822fc8,
  0x33dfabf3d87eafc83a563c60ac5192f520638aea7ac6424d8b0d468cd3f51988a544ad1398a4245521798c52627d57450bf5f212a7aa94455e643526c52fd1a4,
  0x4c293bfcf35290d1a4a54149d156f9678c5414f52aeae8d21f5f30d18e7c97e34bf43e70e314cecd4989d0f35043ec73e433cae7c9faa0b042b8ff3c5073e61a,
  0x79da4c49a0611b2b7ea0e6f02f8de1a88f3123deaf33db1c379123e49721a8a92e851f2716289b5f8f90cd30a4eff3cd323cc9d3fc6913b41648fd07a9f2fd1f,
  0xfcaca3b4c5a5417f9a67ccec214578c2a59583518652fd41c295fa628faf312669a0e799fa8d3795f13a435321fa668b2a53051240d1aff38c5f8b20761f35d0,
  0x4c44d0d7fcd45595d8693149d0d50bf4445fe7ec147ec1c7ea0e44f165dbd676243313e4529273b4dc719ea88a52fd0f54e94a62a9b357984cbfd4f4dc20b417,
  0x712ecb68d0f129ea083e588e4a1818d3af903234531fa9aa5263035429222ad123e4574c9cdfe50cd3282436864ad137ebfc19c3e27d7c7ea0b1141d2629aff3,
  0x334c55bdacf3112ff1fe7d26aa0886a4e53691323f8a53352644984cf13b576428fa5233d41959
            ]) (by decide +kernel))
           )
           (br 79
            (chk 9 4 2 2 6 22 (p512 [
  0x624ef334dd61e695414cd4e8d340c274fa819ff051e6b108e3ea55ea4444f2c43d5e303838cd4ad6752e02454eb41c8293a5892ad38684ad2a66ab55f2edc67f,
  0xe6314c55b8c7a98b0382863214568ab3d98a692447d4a8ab16c991f42247b5588e69a32950ab33cd381a8671c148d38a741e3212acb179a96958f1234e549e0,
  0xa17e2194a50a15764c4bf2ac8f18f1f0ad8ec65822a2608ff819033e4ab38ef2aea14a9868eb1d681c14264a116d0a95729ec3e855a14891f48d66869a1a7aa,
  0xac5a650885314c11a6ad4a82b52a47a14912c55646bcc2fc893e92615af5354cd2a8ab0dc130b1799262a2ba9e2ff3cccf49e066705097f6333bac3fccf8196d,
  0x226c63868a69548869afd76712a219a5fa163a888ff2a4bb446861a721464a8d0e7214933976ff958ab1473fd0a54da5119a9114151d295072a2ff9bb8c2248c,
  0x5448788fa6767c0c2b512234639627c88c9433b3ad2a3060ad333d4305517ccf2d937031059d94c33a9675a07070ce6086096c9b818a6ff428c714c9320669a3,
  0x321a0665099c78a6eb19d66fa3905185277f8ff0d22cc54f9558cd5d9361bc49e8e3d4ad7f98c37a6cfa4acba8aacd2551a15a5bd8c4f1e2559fe95c14244de9,
  0x1a2c6c78399e234a124e8ca1ac77f89cbd4fd06742adc464de808851f58eff33c6399e5bc1e564ad07a58852352711a304de190c1378fb2175a4c33901319d74,
  0x13618daa5591e4852782bd51f23e397069ac345fa1b0110a665374343ea1a37be4fd9d95f23d0d5bcac95a8e4dbac12a851bdea80842cde
            ]) (by decide +kernel))
            (br 61
             (chk 9 7 4 4 5 17 (p512 [
  0xe234c6525521279da9e1f50af513a608f5818c620741354a518e431914156c1c818c71f4a83d531469e2c702f428fe60a547a9e2a90f57f94b03588b130626f3,
  0x95be4721f543036793b2068392b7592ecf2ea50d5f4ed9eff89863c1c2fce61cd4f214aa60bfccf2a272982eb1fe7299e669823fd0738d436399d26950a52758,
  0x2d70da6a2a2834d4e5c6504a0983638190da18c11aa9d8cc9c718aa2c4fe8d0ad6b8d58cc45fe0d73192e75d0c95911bcaba41c9a91ac91bc8fa338363eae2ac,
  0x162236328687c4c9126f81b1c7a92b24d0d8284360a5fa532b7592b10a63a4e0e4aca181897304c92fc83caca5a56afa76ab1d69389b94215c61d98e9d8e3434,
  0xa6693917565475415ba746499e454f57f8de1fef1326f22b4bba795606a9047a4e76224bf18230511b188d416769326a8a9ae8096b86d0c9d7f8bf839c62ac8d,
  0xb4ec49a267886a9267344ed6a0cae0e7187acac1ea4e349493393ae303495ea8976567c95b86d0c1a4ce75876931ea1fc5b4e84f137f8b1334b715a2b50b510b,
  0xa15ba767f2ec52b04cf2bc2dc78954af9594
             ]) (by decide +kernel))
             (br 73
              (chk 9 5 3 3 5 18 (p512 [
  0xd4a460a030572869a44a388d9da86c77c8909ccc719b6320ae520a90890962735bb4d5241c67a0e41daa589f273276544e541e56eb06f57e76d31a65fb052b0d,
  0xc79d97b41e26f518e669828f7c91341c34cf1429222c51af50569bc73339ca8920a6696ea154c7469907107379a76b57460bf67625e8e305fe4052144c31e0f1,
  0x7e966921127d35cd52347a9e24699b31316423051509742c866a314d52f618290bccfd2fd8e6adf4909fb29415ca2c46b8c735d37bd9d7130aea7b1f07242072,
  0xb1d7b4bc84395fa2b4954492225d9a2b4653f45895a8d42895335511e22e89e66a26ad324b10ad4291a6399a550d590a562b652d3226e537aa45098a3d4fd304,
  0x471283052fdca31c759c64ad6718ec66766cd4589e25f9122259a534cd09e670bf3e99a3d55a950c5468fa56a52e5428ad18e8297e856083b1473ccfa668c546,
  0xa759fe354bac5497156789ff2b12a66d258e1630745460c4df23f4f9193132fdcb290fd2b4cf4285888923ce6608c14bbf58e18215a854acacc712a89ca5f22b,
  0xaa4e17ed55bcf92dea39566ac4e6218e6a8f95fcc50113b63a4f05a0895262d51f448a3622e5046c54b2a4827cec83afdca262f531472982ad2348ab352b191f,
  0x51939313d505a4841cc17ecec21ac660bfe567cb1c89a9222434eba7e9ccc1938c120e414e660bf44150a3fcb160bd44de77150e7119582b54d4299b2b7ca546,
  0x1133343eb053117e589
              ]) (by decide +kernel))
              (br 103
               (chk 7 3 1 1 3 11 (p512 [
  0xc758de6aa0ea1cac4485b428559ff1316255a55221625696ceb548950957aa0e194e556a14829ca7c952890ab58992913985b414244895594a46a5439aa52f03,
  0x9d0ce950a64dd9c83a6e4da3e93a96630ff3987e88586a027312f13b3d0c7fd8
               ]) (by decide +kernel))
               (br 127
                (chk 8 3 2 2 4 14 (p512 [
  0x6a444659a89a258e256e31c70d1325688a99d5682982614a8cd2bc3e50d4ad5e950c65d95ec725694a622c4cd31d2a55468f30c2468c62f88d989544499d526f,
  0x344e92a85388bf061a091a953e51231c18e26bf3e8b154a6c2d8ce2bc339aa8917c234b29abe47c98a56992449829531913559fc66afe3c4c20aa4ca14435626,
  0x3a9117e295413552a549f28909d5b8eb454fa2848d428a1235124343ea94c13ad2a15ecd1748d15ea911a2ae72957ca3c638573049d0e6952dd0a3183e55e4ea,
  0x5b2fd5d14a7caac5fadc638a54a886d449d4c9f45897e758c72dc63339
                ]) (by decide +kernel))
                (chk 9 3 2 1 4 16 (p512 [
  0x313703728d32447ca243aebe62854d8c6f83e9c3f5a6898a6be5053f48ac1ed681cdc7c9ca3f4f969a263f4e581ca490a868289dbad07414b1549377cc3656b7,
  0xea224913d4ce618186ab4d633ad8f1317891594898bc4bccdd29a38f579c0c399e21f4eb4e8329cc5d1bd132120e12247ded03699074ec35522861e67f9097e6,
  0x210aa4693a23dea4c4f5908638aa6f89aae963e48e8e326dfb31525190fd4aab43398e0631a9374746bd42443e9faa139936a558bcc3c51379a6e132449fcbb1,
  0xa46ca5ca50582265d64ea562618c37982c72ec4e9caa908a349314c9aa2bd4a0fe6346a5460a0e818398c67d7a88d15272b5662524f50c683b55414a9434c633,
  0xe15a46c64b28faac1f4de354ba2347d4a955466baa5908532ac5d8bb378ce4791a55b1c729223795a6087291a6f51cfe631513953231d1aa915610c6a98f3b15,
  0x9c9ba7c7d1118ee3055a8f6b504c912e8d8fca6ce8c8e504bb948ec1d5a25dea991ca4e9523d5314c8e56495d6a974728891f5321523f98d0331d1a951194a98,
  0xf8732247e984de4151120a949e3412c48d4a89510a6f20a73729053fc0c29a1ca5e0690ab652897226bee318e3951518e7d83855be5418f9ea2bf271123e55a4,
  0xfd5892747e0a2ae9c9aef590826d8efd3d41bcf563cec7ed7e26394f91326f1fa809f257093cc521444f9cc8fd948c13e61a80d7e56d31ea3d472508732f8cd0,
  0x339ca44a872b44c31d4b89cec7e9f215a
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
       (br 74
        (br 76
         (chk 8 4 2 2 4 19 (p512 [
  0xb1120a6394a5887918ea53066210a3caad8a2c4a515260a3c505625291dea4ac60b1c90a767fd761a33c31e9a8699e9327c9dafe0e3355d11ef52767fc355f15,
  0x7e56bacf106d33d5679246e5aec347c8e54d55a3cc27dd64adff052b4cda489f24682a16d73e442cff82a3dea49c7f99e55eaa3cc861aaf0cd628ab315ca2ae0,
  0x146ba9a7f9518997d9398238c54676a395193a4c40e4e63a7c939aecf3066aa48cf3ad513e4759ca9bd263e2a2a6a569bbfc5598f3b18e7799e9390821686b11,
  0x6563ca373147bd435d567a93e46cd556b945594a549212d290d3c58b33411d75d0475f982f5368ae8ff3ae927aac43a8f590afcfa4e4225fe7cd24c50aaf546c,
  0x3342b662628ad5548d8f2cd29ac59abe4296823c95da19231373fda6529822acf28dcc45055b216b846ac4a50b1aec85393e83f98259
         ]) (by decide +kernel))
         (chk 9 5 3 3 6 18 (p512 [
  0xf9e229a9f296da42c85a0e7fcdc7ecee921625fbf4f922671bfd423c58b0524645483a6a429c907235272fc42e9b0544caec8493a4260c544d93b2358bd4fb41,
  0x4d2351e57642f5828060a5cbf91a764fc1e629cbf42e642989297eabae513e58907334e598972628c1575313f50752829a265897eb9217315e472a8527150157,
  0x8f9e412179d563ea48d538e327eabd9a38d133c45595e2a51f1c6b9a6962534fd42d249caba8fa2a9a8af44d1f2c6925ca84a694d839c64adfec5216235ae10b,
  0x5ca9a95a2ac694e5ea3d4a69ea55a2731285fa29a90d3d633d5aa970e53f60e8fa2aa498a4e4837aabe4631c8f25c309faad1c656a62779536315656a631b18e,
  0x72b09dd2e6271ca495a530710798a6a71c6dfa22ac70f59c9aa8d098aac8f63952fd2b4569fa19de697898ad2a458a2a46bbc1de5da6877569faab2f25351557,
  0xad3451d378caab5d8a81843ba0ed756c85150d531ce5a6a0e8acc48a96d5d5155f6428d2ba58c647c8b92c6324c62a8f7a8305eb034d42639b354a9b3854b5e9,
  0x88f917e58cc5393062a8288994a3cd7642f5094a42f33fd350ffa59629ac65aa7888dab4a5ca479a0e7c885a56adaac8519575ca25290b053946431632484b1a,
  0xfa1a72b44e0a3fce590d2449c41d8f29395317e907131589fdf28883ca95073e4bf4460a0ef3fae4a5262d30ef394f92fcfe36a862a9314d17ea92749f11ab19,
  0xb90f32993ac518e1e58a1054ee56b94c51e1e53e4c4e31caef0d598c8c396169da7d2ea503cae471a0e531227b4f96d14d071debf2a52ea10f341c46ca454ce5,
  0x3f4e532441c8d5a5fa8aac423d624b93a4ac455c679c7c9da4f0712b719277994d3e162bf354972741ca7cf6
         ]) (by decide +kernel))
        )
        (br 76
         (br 137
          (chk 9 4 2 2 4 20 (p512 [
  0x1de72d5487927254a02af91f2dd5fa1aac86b3c559e2719ee061f4479ae988e386aacbf0f30faf53353a219f24d46f86896a1a4f72ab4608ab8095a98a94ee97,
  0xba72a370d569dc2791d25a4e94af3434f11c7051c70112637c1d8e59d431e280b1c509561e4c267be5021e6ab1354354f27ab5ca26aad23cc7404f517b56b943,
  0x3f90386a63472635107f7a98e86c056e304b70c75596f012033112d55a254a2071d2a28d8b7430ea819aa46c9d7a9f47cb5c80cb46b9264db947a9f27f89d546,
  0xd7559375d53d5ae50e3869474c4c9809437a85761aab2c53626254956c733ceb49816c7b58992ff31c63bcd1e16c16dc6ab33c7fa4d7e2751b23b0d11d66cc4,
  0x62ba364eaa5ea4dd2b49d2113a3cd7535868a1cd47d083391aa9d809435acc73cc7f9e667aa65a8111e1ae6f1fc4ac9b63d74079509bde74f23d565486baac9b,
  0x34343f8f675a751e4147aa3a83d3d0d4d636404ad26aa0ad6631569315af316e5fbd65aa91353c9920966bbe55627262a93051e6759f31d508b72ac5b956f91c,
  0xb134bccd3304d747b1c42912286ff28eb757c6f4d9ae3d8284bb2acdab73f87f09b5b9763d9566d2d6a1b1d1e2dc3c93b5d67c0c3d95631d361f4fe0ff3e8f6d,
  0x8f3f98c2250a48a5617e378b7295279093a7d1c6839e6a111b7ca563aa2a839c45594a50a2526314614348d34ce316f074d88394a9b1357fa8e30a4d278082ec,
  0x49add070cd3e95a98a1b2b2d76715a52b5c3350d9591ab3a8e295ae8f0c12dd363d8ab6b926096914791b52c5fa4c2ded72b59c7996ea39ae
          ]) (by decide +kernel))
          (br 134
           (chk 9 5 3 3 4 17 (p512 [
  0x59b93b2cf231155897e8283bace3d56dd677d0c31e86acab631e7659cc73be46d59682c4c53564731455052472d1ff3719e4dd1a2e7272ddd655dae72cee575d,
  0x8927277318a9053149dbfc778f52fe76988b7629e4ab8919e6629d8c556a74234ad9dabe422b4f541448abcd73943bcffa4a6327143ab89f2128f030ff90a631,
  0x33d5660d0c5b96363cec50cd541d7dfe58daf2d20a728af2aa7aac4bfa4a02ac85f9af5130e67ab62769a72d2676354c5062976f533646790cd8e8b12de469d9,
  0x454d79d93135eb24ed4382cacb9a0609693d1d3b638ef38c8299a56aac12d27a3a769f4b893cedae1525596293d1cee35ca91dcbf67cd44ba02829435b827d62,
  0xe4e6790116e2ed0649bbc7333e7622aa5cc5ff430cf4168e5b8498e667957454cf31d3f635ce7605e8f90649bbe864845bc55477fcdc3e4b198a2a9b8bf33521,
  0x60ebb9a93032feaeb6d1c939aa49e9aff28ef91ae498b71ca93ae693778ff35d071f2789ca9320e4d9ca736392733c7592f634fcec60c4f1ee3a0eba8ab71d3b,
  0xb192
           ]) (by decide +kernel))
           (br 128
            (chk 8 3 2 1 4 15 (p512 [
  0xece3af8cc699067188334cfe3496e794fc1464893a6255a3d1f2627793ead6a8ba2acf51750a969513d447df295a0f154445495b2d25a8f9073e47795c151abf,
  0x8f50d532d3b8c7394639525d98a692464ed56f91433ae5a2bcab4ed066a1348f0bb95a2a8f8d32764e7d13a728eaa19072d13b1dcb73ad2b69a0ea19c6274a92,
  0x6d275270a57c9cb2d13b114088f26c5d9f45d8653d53a31c97969044087f25cfa5d548449d75d2bb273e51b2568d96e9185b9f4833912b639cb110eb7c9ca236,
  0x46aac2829abbd2b31e46274e6af1567297b2dcb39aa8dbe4c641c49ebb39136a7a372d6388dce459cc6394ff63cb6921f2b749c57956575497f8bb71b1e5631c,
  0x29aa527c4ac9ba69274453a
            ]) (by decide +kernel))
            (br 80
             (chk 7 3 2 2 4 13 (p512 [
  0xca5acd19a63a96622629a8f2cd62866aaa62dc60f1523a35c6386d31dae8d5fd27959032074119af138e3e1aa52be4eb23ac583c1423663d246d2acaf8298ae5,
  0x50e64d4fe5553515e8dbe49f5f8ef26ab11de58cc5036a94f2aa6aabca0c6d036691b2ad8b1d23e354a3a6acd174779f25fc7e3a959af2d19a23c3eac442cf33,
  0x4bcc4c
             ]) (by decide +kernel))
             (br 152
              (chk 8 4 2 2 5 15 (p512 [
  0xa9aa56bc63e3e4669ab1d4560e12e3bd0c9348c8d8f24b49c3ea6c5690a468931ecb748cff3e8d31e48f2113e2edfe55a363cbe47fa3c3255a2e91e42cd5eabf,
  0xa47987b54cb43b9761dccf41ed63be828d7a8206793e8bb53d1af502a234ea9aab5f231ca0b542a66e55bd62ab10d5b5976454d53e889156f12b48abfdc648c9,
  0x8ea760e2dcbb1528d2ae36cd0f92ec9f3046097631d2dea1f59a2dca5304558c64fbd4c58a9e431cef9095a107211d47d13b41049c853a484fa791563c8543ea,
  0x2d1564b8c5454719570315aa98e8c5456163d4c57c8f952974569c638cefa78b70ad8e9e2e317f8ea231f4e88aadca5314bb1e64ae82a7c7e5a53cf12340f48d,
  0x4546aa0f1d274ad091add3a2752762a2a1c47d6a8a43d55a55a36f118a3162ac90d78e8155bdeb
              ]) (by decide +kernel))
              (br 98
               (chk 8 3 2 1 5 17 (p512 [
  0x20fac89caa6c84484cdbccd4bcc54821f3214544adf2b72ece27913e5b5491de82c7d9a3d50b414cd12346deb910ef4492e71037bbcff2799b493ac82c7e432d,
  0x7646df2ef3fc56b8ca08ff27a0af512ea3c1d272115688a360e291aacff33446cba428ab9751b44d0642648639f2ab282bb13a9f82cd48295d90aa2534f52ef2,
  0xcd4d94340ce328641a06b72763d507a0c8c379053963f0b4b83b09e66d0ca3b543fd0681adc5460666ab47aa0a66aed3e4ac8e92e7595a5d5ea918f552a76ba1,
  0x31d3b11d46dea75ce495a3b412831fa4c145287d394ff5b96d334428ec81866a14ee5ace7431ded55586aaac729d681adc1f56ed73f8639cc7f0851fe468193c,
  0x2aa5553aa091a2ae371d02760739505ea246b7839418f9391828dbe55d31e5641c83aba40bd471bfd3e
               ]) (by decide +kernel))
               (chk 9 5 3 3 5 19 (p512 [
  0x951d1e74faac7e5a5551f25aa58a08a6ab1d4441f34340e3e50d1f66838cdd4f283651ae5d7ac8427deaa8a5a3e63e47cd7559a6b12822aa692ae868fafe6aad,
  0x3b7887d8dbe63a4862253c4e9562ad2f411564e99483975ca26ea4a82ef23aa08d72aedef51ca2ad1b1f2f37a9741ab1daab344fafc1235d2ec4ea7deab11ca3,
  0x504f1aa93741d231bc9b9083b96e9d1b5622bd7e3d636ef0e3a489ca86f5287559094166c0caa86d5256246d7e1124ba8667bd6422c4669ab2781a7c53caf9b9,
  0x549a1a166abf20e7c8292c4f12fc505a6589564bb5c3e6827884e8a73a5049d3c64e0c68d8a4ee7d2d65794a7c8a53e6aa3c6da67d0ca188e2ea35ea3545fbd4,
  0x62a46c4750e5a3544b9ab43236082a925e5a1962aa09f5f2042bbe3b43292a095750eba7d0a92c4faa1cb41f69238a36422bca1a36ff4791d15e2391e6d0e36a,
  0x7305ae26eb7a36d760d4716e559ae46c4eb5d125ae93431373fd6e5da367d908a90a927e6e8d9f4564f985a2b2b504549ab3509f389532158cb411d5e8d93750,
  0x7d4f9c6423fc8d1062ab13522a47b2baf924f412568da7e0a2bc918a560a764213cd78e8c124660c846088f35d5678c751b53563351f254a562dcfa5bdfe4ac7,
  0x872115d276428a84ec85152086babcab454e2792ba525410c1a0c0cf905553d5d7ccde3a2747c9827d2569da824d2828d06a304fa4fd247cad68390740cf93b8,
  0x182852baa0cae4e9f04d1c49e468a92942ea0a29555ae877a0a75ae25ca513a52c14549aa8daec5d14ac13e849a74a925cbb13a55b0479a0aaf1054b95646a7e,
  0x4dd6915e5b87b274c1819491c5f33914a4e982215f3412867ca6e5745bd050795a36
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
         )
         (br 160
          (br 55
           (br 145
            (chk 8 3 2 2 4 12 (p512 [
  0x99c8b725c8f9846ada55a4d42ad8f2d18eaf6284ba94b1162a92b477a06b798b34aea9a5c8c511a55b1d351df03668c70b779898eb15681bf5155895d3f5caa1,
  0xcec598aa52a47a98a4fa4c843d6ba7e951234775684ba4283a958e4551d2432d3f55154c4c2e4ff3f6aa16e55bbdea1ea9b2a4fd31e62b10ff3f54d3be2a1a4a,
  0xe5202a7c55294d44054afd14a95a0e1074bab47a9e6aa4ad3923aa6c1d8a2bcab2
            ]) (by decide +kernel))
            (br 114
             (chk 6 4 2 1 4 11 (p512 [
  0x262aac62adc49ae494a32f309f2bc9b5c90725af54654a2bd1b2107d10aa6aa48d11bb1a960281983050fa269fa1ae3cd8c4f40e0aa11f2a6a6a0faf334c9ead,
  0x20
             ]) (by decide +kernel))
             (br 59
              (chk 8 4 2 2 4 14 (p512 [
  0xa4b66a2acb7324b98984fae4f9304c18fd71a26a529a60c0e0a11a9f2ac55bf50a1f42b95ea51b4a3c1c949ea9a97331589013149898b2d46462a5a89cd59a79,
  0xd52160891968c75796318269c0c7aa7d5a4154d3c4ef5c846a94a6a3ac18c84893eb724e0e16cbb14a55b1c60bbc4d5a7032a662b125a314b97a89760c7ac0d4,
  0xd331d72172639532d1af1b528a5152b95b863cb58a3fd4735d0760c1431dfe759c659d4f09a3ecc498ab4c596b345292e1c6c5236d782823b8d9a335e6af12b4,
  0x1b45290a549f47ab5c95b1446d76355524292e4f0822a49b16ead69863c74f92bf358d967202a94855796c4c27c
              ]) (by decide +kernel))
              (br 129
               (chk 8 3 2 2 4 19 (p512 [
  0xb545628d101668669fa116d2891767d528a53251a1693e91e46bd56255d4f4d52b1b498da5427911a4652145456c747fa343e95afd588b6bd498bf4f24760ac1,
  0xdd29167b1cad05b48a1334c924563129508ca4d92247ac4a8a02a913647aac96671ea3e992568f95489f22642136fd4656282b4c484ad176ff3ccba6687fa3cb,
  0x12bb4bd50115641ece20f2bca847a149711e2c98f4f0ea52e56ea1151c6568c7cc9e37598a73474
               ]) (by decide +kernel))
               (chk 9 4 2 1 5 17 (p512 [
  0x9b1c9c8e3829692e5629f0b982962b491b89aae6e0a91eab14995f8344e0e1ab1358c89dac9ba433b10669a2662ca48d9766993746eb62eceb1fe028fc156f2b,
  0x82a428de7c90d9d27632bc404f1828b1926f5589057e8ff2be730b082a9490a26c669a2658d06ab07fdfcfdb18fd6993189ced8e4ed13216ef1137fa16a910b4,
  0x9bb1c34c969ba5aa9898ef2a313a58448f2f344d2d226a5aa57223e899e74755c79aaf37758f928e7fab42b5ff311aa56ae44fc6637351fe9488dd8dde549310,
  0xd3c4b8c654d9c5be3c7aa36ad7c883a973b12eb725af3079a4c979b8b6a11ea90bfc2b9263f51d2d32d44aad8f132629ba3e47d959094f65569131b497fa7951,
  0x94b55d486c73b7a8ef54ac44ecf952e424b69214a46cb963cb60216e7cce60e3e63e1ff2d273074851f5488da769f2ba4ee428db1c7abe66f051aa5684d98c50,
  0x927cf90633be76f53547cbf6964a4809294dddf155747cbf4a795d3e6628fcb59a7915a13b49bbc3ae3a9f8388ab0671bbe1631d2d7f9fa31c60e6e96c2d4b14,
  0x66c63fc8ca02c72a4f9242f3578ff1c6fd1ab1d8d87cbcc71bac98c2c42dde908f9a4c6c53d0177cec3154979c7e5acd1372769f3e62a9693b2775d5b52d7a92,
  0xad315de638ad54a4c2adde638d554a5c6aa5a34deaa5089719553155a9683e55a62a2479a15ea548852a5aa1aa7ab4d4a4f18ea49f25b871bcceb4ed011de63c,
  0xd50
               ]) (by decide +kernel))
              )
             )
            )
           )
           (chk 9 5 2 2 5 20 (p512 [
  0x95f92d0b74b9a63e57e3ccb996ab44b55ac516e4766ef51722ddea75a74528b946d5a3caea6aa7e4227483a3e47e9280a848fa56839d6b90b7429faa92fe0ae5,
  0x8fb56fe5497e2fd1b05508fd11e54b4d1b0897a95b211691dd1f5bc146a9fa795292d3d43d4ad2ca92a560be45b9722e62a9484f993073bc7c9ea5762a3be5b5,
  0x5bc0c8286317d623ca7d3af5041b1d313f5525f9ea2244c6aafd08990a26f51eb2d5684b93e892358a3146a9fa3f6363d65aad498fd4545ba37131faa597e790,
  0xc14a899256a2abf16e5897e77cb412b98a4e9695fc8d7562649e47198e9c9aa788f34ae0e1e5398ac853e0975bc4c83414b11e431c83589212c54a44c9141497,
  0xc8f0fd4d81e4c12ca4d8eb12b4a5bbc699925696277ade562dc5696eef31c3bd155895a930bb44d5a971de91ab28a9233fc89be8ef96a96420ce1a6bb93a3a58,
  0x350c147792d1ff035698e44d374c45da2698a47033bd4a2948ea624698f0324626c93988ad8ebbd6231c91ac4d30b163c7458c148297e899df2da485d8f685b1,
  0x7c7f9c638d8f01126a4a42a39c7074f89f3c50b1c6ff1c62348395c055238d2b1ab6d4760620f49404ff20e225594f8719fd524de172b14d3ae569c89f2a64f0,
  0x36952cd988485dea519a9f62c542b5fa548c52a65a4b4a93f67240e2a2569dbf4c53551540e26226d54e477c5697010ff3f54a295623fcfd4e89bada75a86b94,
  0x9f7ecae622fd2140d6d5cb5413ceb8e8f289b14256d5215294e5fa90b34a4a3a90cb4819133bcb1226a15299a1765b983032a4779a6d51de718fd83a94588a1,
  0x1b4ef27c40c9f909232dddf55094c0d4b44caea9a83a27955254ab2883a27314e4ae95b98cac3cc0eaafd0f122444a863a7e858bbcfd
           ]) (by decide +kernel))
          )
          (br 88
           (chk 8 5 3 3 4 17 (p512 [
  0x18ce9f244908aaa6aa62a23c8307a3e4fe9f35c638c25d93e7713a46c84a996877aec24479638fe2373177964468d79da0a7fc845763a8aa62968ff3fbe526f5,
  0xf89f5099a1e694a16ef3f49d9e71f3fe63150c75fc8d27e763e5079b893a7c8f11ebf13e4e9e42c94a56a36622943c9e29f0f69d2de420b74f9531d8288f20eb,
  0xad8ec8481891a56c72eb03236a91a6296071f13f077e93977a4223efd594a57ccc4948eb491e61d4f97e99aa4cb452a42918f1a48f94ac63a064fd25430514a4,
  0x252ae860ab5f31d08fbe5077ece4286
           ]) (by decide +kernel))
           (chk 9 5 2 2 4 20 (p512 [
  0x8c79456ab0b15a356628abe5de4b5051fa7cb4c429caef47e9218e3fdfa22a9f23d0aa90ee5d9de4f9faad15a0f6ad2a4b21dc9f21a963f58e8d1f264b05eabf,
  0xcc2dcad809e6a4a62f9968b72b419c04e3252569763162aef1de5da2aa1115779c72149b34a389f31d4718e95992f126e95bfdc625a8e9f278d56264ec356625,
  0x3bb1c529423f95a4bbe527130ad2ee622ecb79c8bb2de521114e53ead256bb7e89d8295522250c1552122c51de81aeca98a92b13e44d8e8a92390bfc9dbbc88b,
  0x93635d0126d42b749c142ec2a5f281bfd1e3f8e34b83a8ba5d9fc8f25663a6c4d8a6775b8b74ac8f0972dcae8fbe5033d8971422343e172a53791e11aa525c9b,
  0x45b9c64f9497fcb4839c680ce5422e4b74ec54a6c819a68309f48d725b9ec38cfd5ca3447d375bbe49ca4262c2d4a31ce51cb0118eff1ff4948441d3a7c9124b,
  0xb54af949c8412e83a0d3e20c3a93e2da756e38cd3103378b77f96c5c8820cd6e46a0d522167f91a2e902429aab93d4c91f2b73d862a8eb74d8b92a420d6e5cc7,
  0xecff18a72b245694a72a0e9f0c55d9e53625c46d079185735e86f934c69a86194baf505d7abfd6e2ecad237070ba294ad3948d9dbd44e5ea71bfc25c8d568f22,
  0xe52dcbb4f8a5314e5469f33114a94d4460bd4529522d91d454f53d8f22067ca94a90caad8591f4ec9b9eaff1e53e1e27aa5c46aa44b869a94c93ca7d7622b0b1,
  0xe50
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
  (br 151
   (br 150
    (br 124
     (chk 7 5 3 3 4 16 (p512 [
  0x31ea46962d73ee1aad15b91ad64366646df70104ba94a96399e9b89bbd4a1525f68086098c639ae8b2a280a6c66a7dfe2650928f491fe9dbee1a10ceb35d6f43,
  0xa492e9ca2a4dc8d8ba9b8f2aaa94d5578b19e7375491b5b93758d232373358bd4a3a36525f61ea8d33547998acb4d339dc349d95e99879cdc8d9ff497a92
     ]) (by decide +kernel))
     (br 139
      (chk 6 2 1 1 4 11 (p512 [
  0xaf2c54a7597efb09f455eae309f7d88f22d828a9d6c3054a969286ccc31463bd4fba48a4d6e4a27e6ef308f798f33d4c54e53b8c95b26ec37da1a97
      ]) (by decide +kernel))
      (chk 9 3 2 1 5 19 (p512 [
  0xf93358a7c6aa36e514986a227aaa4caa6686aca51cffa49ae3ae83431517a84caa4e527d5b379a8af13f371164353739d0cf319e2ba1679a5c59d2e9bb0e42fb,
  0xdd672f6c31ec3da2c61a7d2e1bc2b9aea12644fab48687fb5abca90a92bd8639a86808b279861d1e32970b92b5134b93e57a95ca147b4ab2970c679a1a2b5335,
  0x45a42d77a8d731e0239429b273951e394eec70a593a7c63cdde62ced335ca1c847a89f72a42f34055286c945de8e2b9aeac8af9b8b12b462aecadaf6b4c9d821,
  0x99ef53ae43431ae8594344d0b4e6bac3854b5ce36190d21b09485fe44c9aa4289c24c3798f375cdc5c91671a6e7294948417260b1d37b3a42d333c5295a4c936,
  0xcd544c7a98a89d24b490171c3431daee53aece1095758ea39fe75c650d1e65bd4d848e3b5d24a491548e027ad048c9e6c32022e4c74b992d79a95b23a5756bad,
  0x612e3ee0dea3cd238993249d5d474c51e6cd2fe9268c575ea4ca2680b1cd572891d7509212c10ff405163e986e333e1a404f52645cb9461a2a4b99f0d5487d2f,
  0x46aac0450626ff226f39aaa45055dad986679092bad762d55316c38cc8461a66b5933699237f8ff80860cccc371861c8cffa3959464cf56d05406770d18a8aa6,
  0xd746d3555457b1e0231d3312f3b898bf11ad733c8dc04eb0c780c169246461c4c7979b949987a9c74d4e6924c91333c89bd505226f37287b48c61b8cd70e389a,
  0x1099505fe79884d35478c8f515b7a92989d0489a6491c24405c669ccc58a3a6299a89bce924549d226b1a328dbfc8da264ce9af51638ca26f39ab1cc8a7629a,
  0xe30f5a392f1959d
      ]) (by decide +kernel))
     )
    )
    (br 75
     (br 137
      (chk 8 3 2 1 4 17 (p512 [
  0x494e9b0f6a50a7264f64dab60629c4b294a92e4436f6819825c9ecee234ad324c1172c3458b7b94f14364618656b95e6394f54758e10299932549170331d6e9d,
  0x28e52ab290f70d1e73756b041f6a1c3475cdece1caf32dd8e4d47dc3486ab5163ae0b0921a05d324f6ad26a46ae43ee1a7293ece19ef50b92a4f161a243dc1c5,
  0x782864ab4b92fe1a45478c1dea31cb9232f54551d798f131caebaca0c1e46132a92fc43619292a4c720686a66b95ba2c868e518e9bc746bc34869ed4e4a4c75,
  0xb656a6f035384f40c526070d4c84caa4819ecf37db947ca6e5fa52435290f6bf2e5ca29499ae4bf3c9dc5b8f52dc9b3c9ca1e46f2dce591b1c389921c572789,
  0x953e482cdd354a48690d17347506ce1b5295045c94a95818f51313692b5da89e4
      ]) (by decide +kernel))
      c0_sub_0
     )
     (br 78
      c0_sub_1
      c0_sub_2
     )
    )
   )
   (br 146
    (br 139
     (br 88
      (chk 8 2 1 1 4 16 (p512 [
  0x44c482bd4fda1820ce69522d86cf2ae9c99e1e52d434ef336b20f296d6529aec54349824a95e252d717c7a9054aabcee1e6a1186955c8af1bcd71c6775399f23,
  0xb496a82fd1c705ad95b2a4c8aba96bd5059b941416421a6fd1fb0519495a0aa14a95d4e4c119b5b4b632a526e3c8caaeaaeaae6bcb4ced05ea55e3a2551d50cc,
  0x13e869fa3aab4168fb379f5050d37e90586a329521aef0a4cb47dbf505608a493e5cc
      ]) (by decide +kernel))
      c0_sub_3
     )
     (br 145
      c0_sub_4
      c0_sub_5
     )
    )
    (br 139
     (br 75
      c0_sub_6
      c0_sub_7
     )
     (br 69
      c0_sub_8
      c0_sub_9
     )
    )
   )
  )

private theorem solve_goal : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have hc0_r135 := hor
  apply main_closed_0 c hn
  · intro x hx hbx
    rcases init_r_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr112 | xr101 | xr135 | xr217
    · dsimp only at xr108; subst xr108; exact hr108_hyp
    · dsimp only at xr112; subst xr112; exact hr112_hyp
    · dsimp only at xr101; subst xr101; exact hr101_hyp
    · dsimp only at xr135; subst xr135; exact hc0_r135
    · dsimp only at xr217; subst xr217; simp [c]
  · intro x hx hbx
    rcases init_b_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩
    · dsimp only at hlo hhi; simp only [c, show x < 217 by omega, dite_true]; exact hmid_hyp ⟨x, by omega⟩ hlo hhi

end OMA.W315_112_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := OMA.W315_112_H1_R1_H3.solve_goal
