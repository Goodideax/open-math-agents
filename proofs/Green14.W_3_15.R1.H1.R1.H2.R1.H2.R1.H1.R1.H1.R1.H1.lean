import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_112_H1_R1_H1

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


private def rootR_0 : Nat := 0x2000000000000000004000000011020000000000000000000000000
private def rootB_0 : Nat := 0x8800000e000000000000000000000000000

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

private lemma init_r_0 : ∀ x : Fin 218, Bit rootR_0 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val = 101 ∨ x.val = 146 ∨ x.val = 217 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_0 : ∀ x : Fin 218, Bit rootB_0 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val = 135 ∨ x.val = 139 := by
  dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem c0_sub_0 : ClosedState 218 (0x2000000000000000804000000011020000000000000000000000000, 0x8802220e000000000000000000000000000) :=
  (br 113
   (chk 9 4 2 2 4 16 (p512 [
  0xe216af55a46788ab9334e563bdb0aaf46df2314a528eb192f5ba3a85d4cef638a9a2a9cbe496c16422bd1b3c4fd2eef94f93d2a2638b98dbf52149d1d4466b1f,
  0xd52b698ef46d0b10b46e8e418af9ca1c46e0ab763c8c0ad34cc990d8c63dbe0e958aab4cc9858f93be5b2f01b2ae76484ef78abe859ea2fc85cacab4d5fb270f,
  0x391468c992efab87cc14f546448a3a66a0a959f2bf1224c936549fc6997e50dea2fdf29f19a556de8dbbd8f0b20e475352728ebbe361def946e662fc9e97f534,
  0x28b8f20a699435fa8c3360b21a39053c521618849fa35d0d310c5a3a3ac73be6b1b212b1a6663a3231e22314bb98b4730e372b17e9c9de648a396295a0ef9699,
  0xd35b9fc998af4cde29f13b57a668c992ef1331faa8a73534ee0a4151966b1c63861b360aa095351d0534df277c8420b1d4e5f220e5fd8cc90c5b1a3aef9d907,
  0x99957789a6af
   ]) (by decide +kernel))
   (br 145
    (chk 8 4 2 2 5 14 (p512 [
  0xf35ca710b54cf9565de872ac7c9e2b3a0a8dadd8f330912255e17e9e9caf919272c347cce50e9588729e3f4f557a3f592ba2bcbc54d0e51afc489ca6bd9e16d3,
  0x666b1b1ca55457d6ce516158d9e56467986a93355f53839aeb3821d0d33de2a32bc9ea36c910e8d857a1d4667a847ca1a8dadc8686f51a36bf778f919aacacee,
  0x6f136b7295fa4541f3053796f07216d79cb1c66a7aac9615be1617f4d1e2569fa859af512a30918e5bdde82d661a14face158f16182942af2fc4e55a8ebbdf25,
  0xe50c4bc56745256a9ce48390e1419ebe50d8a878c1e72ef25633f265187cce5090959bccd7e94578878be4e59cabe0f5715d4aec659e2aab9ca6b907848959f2
    ]) (by decide +kernel))
    (br 105
     (chk 8 4 2 2 4 14 (p512 [
  0x77a93160e3abf0f93f8992c4b7a3695afc6aabc50a14a517e2be572915b1114b5f95e7a8f59ec756e21cc70c2af858b19cd4f2427acac2cd537c9ea8742e5f07,
  0x7d9c10ee52e52a588fd86e0c7e895869cb1f1caa2aaa5bd3e1eb6f6b8d7848bdb06e5434f996cbc5789513f4f2bdf218ea7a7c369429376830be50d3b50e15ec,
  0x870fcaea1b6f0a1578e55552b9da7ca384e20c5b4fa123b5620b37cd3d0d43b5c4a9ca57a1b2711e49d8e555474cc4f91ed7b
     ]) (by decide +kernel))
     (br 143
      (chk 7 3 2 2 4 12 (p512 [
  0xcced5f59c6c8487311b50c24ab3c4f956d0c21b1d54d6e67ccc7c9ca2a75746d3646cc92ad27568c74e51b236c928688aa6ab778f939455df2a9a4eaf3bd9f0b,
  0x33c9f434a09535596eaf15678b1c9a8304cf4c6c67
      ]) (by decide +kernel))
      (br 153
       (chk 8 4 3 2 4 16 (p512 [
  0xf93bbc7697e729ea4e52b396163c56b5b898a72ac83a942872bd7e8cc2c43a129c9ca60a8f292631d778565430b6b90d54c58ace82c2cab7c87297eef41e36c7,
  0x3685bb4f50733555e8dbe5cb072368ea522530746d0b64866c2d078c8acc2c39c1c85a3ae546c1628785a8c58b3d4257d0b0de3393e3ba3646e3aa310eaf5f8c,
  0x39444f59095146cfd2bc8d90b415fb2b3d4889eb21548cf2429cabc4e55ea319e51bc4a995333cd595a3633d46a11214e4678b286a855e434f151a7df2232a3a,
  0x3954264d656723a28cb14ac4ab24a1ac82b506a3286ce1eaa7a56f94360acf2fc8d8f55799e1faaf4f9272a6cf1dab78ee829aaaf27ca3a2242d557ea8e1a58d,
  0x2e4b78f9
       ]) (by decide +kernel))
       (br 133
        (chk 8 3 2 2 4 16 (p512 [
  0x91fa325462cd0ee58db3c5192b435828d95e728c912ae567856a5452839aac835eca14ad4dae2bcc710661a7c4fb943969e56b5dda35c67d9c6bb1cbf395eb27,
  0x84bf7c939272a1464bf325de50cb96b9390d731d670d13ef972c6c284c921eb23265e424fd8294341c8714237956f92cd0d142ef5195909564a3aa8c35052b2f,
  0x7335cef418831cc87a989f35e866185599a8c9bc8717255dcd0509fc790f532ce77d0d8e2bd4f09b37a8458c652f14272c1d05519074bca364d5c30e8e8e9392,
  0xa333f435cc59ab297a3282b5c28d7337c1c54e124251d3968ab78e554d5596a72415534bdae454a34e49f83dec978ba3c90e669
        ]) (by decide +kernel))
        (chk 9 5 2 2 6 18 (p512 [
  0x95f2192cf31c64a7dfa474f97a8fd434f51ea7ea329f72ced46242354a3b35e2af3d43b59e1e29f518f93b4ce3c43f1cd7e21a8ebe4ed5785fbe52b7ac6d8707,
  0x57a0e564ecbf8da7d8e1f290c142fcfdbea0a64c7478867abc8297e4b4f92633c8a8fa6290e9f5ef07471312be1abd828f1bc095433e3684a1451e1a8e97f452,
  0x68e90b3c7c9df3b59c6d5e237052a6bf17f8f1bc959213e6c652d2f25672aa6fd3e5425ed0d7895346d218cadc58d1d3d4f949878a0a59304f53e4e5418bf2be,
  0x15a62a0a398ef3f47349d42b72566097272915a38f13e50d147779ca7c91d0656ea61df5360d4725677aa76349d6e49cf93f46aa1af167cec5b99e1f2a6a3a29,
  0x796f6363d7b2ce7658d2b2cebe730f94999c5f8a8a72909fd6f19c33d8d2633d5f5bc2427f2959e4f8cf6359d1e362b75315377d1c508955350d1d5e2729eacf,
  0xf1925f96e254ef42526cf0ef64a0a78acc33d6e7787f598cf2854e33c63256b75f9ce760dcfd57c4fcecb723aa692627aef3e57b9d893afaccb187cc14f1bb86,
  0xbcc72fe5678c445659e9893bb7a2a5be124c4c19e581484a6c25158d9eb434bc16f5f04aab4a96496678b3c8e9dea0a8424d0d2859ebf3f8ce3b53d2fc64d275,
  0xf99e9538a893ced2b3263a2a6c752e530919e1265659e7f2bd5a5f92160849ecab7ced5f21c596b29098156acc5159ea30cf9da9a1fd92938da530d2de67a122,
  0x2dc9f46c588f92c672ced5f8d91b2bc66ac458cc99d89f1e6573554c
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_1 : ClosedState 218 (0x2000000000000000084000020011020000000000000000000000000, 0x84008800000e000000000000000000000000000) :=
  (br 162
   (chk 8 3 2 1 5 18 (p512 [
  0xa0a139b1450992ad84a0288cf485931869d62663da4280afcb33bd1626478bcc79aaaad4055ecd21221d9f49dde5492741d5566c84bcc76a04b9908a9809f2a5,
  0x9e42ad1da56946434ed2b49f5388389f989830d29721036434d275ab486c057e10bacc34ed0ed83a9aad10301107aab055e305312cddf270a1729e63958a7695,
  0xdaaf21229a91a8e3aa5499bbccf86d74aaa8235542404b599e83c24f1868a3cccbb1aa788a980badde47cef1de57baccf59872bac759e651a230734c69a1a78a,
  0x2fcef518b9285e27596651c99c2d1f41d0aed1922670742d8a42dea51c62aec7292b33192d3869aa4850d29d0776d34629ea25472c1ccf8696741c83b94eb2cd,
  0xc321cef18abb14741d2a6293e31576254bf51ccc2fd2ad313e
   ]) (by decide +kernel))
   (br 144
    (chk 8 3 2 1 4 18 (p512 [
  0xd8687d33502a91766793ea50bf728b16b90d0fa86b94f53153e21d27232d717ebb518d73d55229aaeb5ccf5294d4c4cf232a0c1c799ca43aab670ba9ac9d5ab9,
  0x54f3589315d94d193071db194455af1192729a6a593e29cd35fae65555a09fa5c1cef5999b2ec9997621ed640a7c86b0de2a315583aca7a9074c45999e83ab4c,
  0x92aaabc75acc5f99e6baec53834d924fc1cd733c306aa6b99eaf1553960eb34a8d72ed620ff270e54aabc5faec5dcc532194acd555b0d12a6698a254cd579355,
  0x6b9
    ]) (by decide +kernel))
    (chk 9 3 2 1 4 16 (p512 [
  0x957885a7d5b3ac3694ad70d386c1c4360e52abd5221aa726a0bae540499284cd20e952a4ad8685d43572af598988bb59c34395aaa6a131907b86b0458bc5df27,
  0xd3519870720e41dca6b9a7310ca2e683d54c9a495d98b061a42486cc5012948689f98ab675afe6a18a5694918669d64bf8390960c34a6a6af113e8388186a6ab,
  0x54ae467aaaa1887729e6295f2434e554ca44061acd9991129b0d20ef978abc5f85f922ad204c32ec996a85d8fe9f1daaea85722fc772b47f0d31fd0e4f84f29c,
  0x13ea59a75d86864b94a53346bc351e2e76f3ac6b9e74b5465208739b95550c96baaa5557e3949554a86314ad808c95554367c341af351ecad4fa0e41cad86907,
  0x9ea9d9071ecf315a7291e94b5c21d4e304f96bd74324a172a6b518488710e3c53ed747c43c1c8397e9da8c8f9826b94a435f283a9e66d31ca5299a1ca80b5cbf,
  0x293f6f5f8cf2fc5f99e7b19f3b17f1348c9a9caf30372fd0e4f9e6bb538434e56ba1cbf42c4388715c1b6b97e35c6f9da7c6b9097ca46ef51ccc8384f90f0d98,
  0x7e67a1c67b5cf3a584793cd51ab671670775860b5cbf41c43a0eeb51c2419a4679867ab4a54386ba84c920e84bcc77aeceb4f867a2ce53bc9f16743a0e3720e7,
  0xbb28c75a0e7cdac28d3ea18f679e1c43a86435195da2d512ce6b9662cea21
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_2 : ClosedState 218 (0x2000000000000000084000000011020000000000000000000000000, 0x84008802000e000000000000000000000000000) :=
  (br 121
   (chk 8 3 1 1 4 14 (p512 [
  0xe521a093472a6684d4616424959414655e3955b0747e7a112af4748726ca897647c2d7210c63a9c838b92eecf0b14a6a9512ed1f090a56396784a7c83c764ed3,
  0xc55ec91620faa69358e31c14ed5588f53946a9b55f4d0d5729ae4d99539656ad4760e15ed54a42869a8e83eb5562c735e122ec8f2434125690aba2427d2b6aa3,
  0x4d95ac64394d0d729e97479086295e56d3499cf4a0aba4f68f154749ec4df2f122a7783bbbd7683884a3cd729c80aee4e758eb20f494d485a0e94b94a9213213,
  0x5bc854545762a83ae499cf45758e21d5ee523a77aec72bacae88ed255d1a9d7270e5639722bc4590ec720e63a2ab9999d6394bb84c8c204a94558f2a22a68b
   ]) (by decide +kernel))
   (br 133
    (chk 8 5 2 2 4 16 (p512 [
  0x7a8c5b33c8a99ebb202af5f923414639ae57bb46397631d46f91f282a9e9f69ccc2ee64a230d1a634d7f49769c61da80b1d0d828d317ec72e472bd5054068327,
  0x15de2ec63bbd074146a8d556be57f211ae48cfab6a9a56a028c852b1ddf0910182992325de464b66790133c21d8e5d99e57a84a4a8ac9918f5136ef13e27ddeb,
  0xdeae9413b51941da62c6d733cef91a849595d4ac43a7da651d2b578f93bcc75dafc2553186b244550d2ed456987d5342eca32c91279145529aa2a52ad32b5f25,
  0xb7a8227ec2959eb67155b7a3c1f54d3b54a504af48d2a31d0d4fb5d071ca4aa
    ]) (by decide +kernel))
    (br 119
     (chk 9 4 2 2 4 19 (p512 [
  0x1a593d405d640464a1a27a2c465e25089e405d69b16e5488b50b1c5093654afe6621a8a98e6f1e467afc0cf21f222cc1d1d46501999d621ccf11c958aa854723,
  0x1a47c264ea119566a9a35a222c44a98e35a03555fa1227c9514ae30b32964e8f4a5921ae63c24759caa998f0708f31e132710e75a8d43190bad1d1f1475b952f,
  0x46638732ecc7958794544096e2dd31b1a8f0716383cade2166eb4cc99c1d9232486992989e27d20e4cd154c45d90e7d5fa8280b9413f074057e7909f1fc8713e,
  0xc344ce1a56d842b61b45a588727c3ca12b1de53118e39d0ca32866859e52561a6a2a3ad3b8386b19603555f8a31466793f632b5e232e71c1e83271454a541759,
  0x484d0c3eaec58b1e56bf28a394ad41e962b5e20e6719dab751d760e5a6a7b072ed5f22e66c92022c6eb28c51afc78b260e95d0459a02166732eee6425110fe5d,
  0x22a3e4f2bb99f0d0ca718b73c81d73328cdeafa978731ec6a3c1c4455a589772b0eb136a319e379987328cfe4cd8e07383d5
     ]) (by decide +kernel))
     (br 113
      (chk 8 3 1 1 4 16 (p512 [
  0x461cb1ae7053784fbad926984f94e21d5ef13e55a2dcc720e989d6535f29f1e2c9262759f2ad8f9ea95c846984734cad12a23c845bb1e0e9a9d641e0231deb27,
  0x890775c7c7aa0258d015b54d7c92312af14061a0bb7c9eb13ae89564891abab731d6395c542fa2a12354cf94895a4cd533e4752b44aa48ad54bc501839d695d1,
  0x34cbf3ac2958eb72c682a028c9920eaf931da7070ad7c9e2549d6aea6a86c8c58c63c1d1d5dd237
      ]) (by decide +kernel))
      (br 145
       (chk 8 4 2 2 4 14 (p512 [
  0x290d56cccb7c268b070f1959ca50884d14808aeb95f8789dc8728a5cafc43c7d5e1fd0526c4da847c8e52fd61526663e68a8126682ae45062a82a3a56bc56eeb,
  0xd26aaa4f5f252aa6661f286d8c53a634d424e50372c4af458f9404e55194e3b501394f6534cd5bccd8e3e55321b472c669cac95ab42c2f13d4f9525223d4ed7,
  0x3c50915a959f209454cacf9578b18df0d518d516128d4947696f9848a6bc549554d3292aa8f19e93d56be44597e57b943e61a66885335e243572a31
       ]) (by decide +kernel))
       (chk 9 4 3 2 5 18 (p512 [
  0xf9ca83ccca99094cd7ecf89860afd192dc7917e66ece89cd4b3090a7e66518732e513151a699b215f9670713d5f91d9ac04132e55b94659890afd0782b4e4eeb,
  0x2427e0a64d2c9e88b1fcb9515295bb4d660c661a7d7b26a83a42455f35520283b2458e0ef120261a0e41d674117e84b4e3e2ecbf1f24657e8fc250754469a3a5,
  0x5854319554699422b6ab45296c90d3a2a9341728b915e28cc54c8d55489f3254a1e2592fc5d395734d0bf4fb3414a4cb4d6e438b72657e4f992ad909055bd9b3,
  0x2889930d5694d3542de1aad4f66689bc4729ae535e221cb7296b63c68e2dcaca8f4d20b3d99a268ebe4a590a54856c85eb2b69c1ca5ac6699862e45ca62d3149,
  0xcf13e62629c90a8b7315a728cd61afc58de2434f16497f4b0f1426c65b96689b1e565bd615ed15394b95155328a5c9ecb6a1c72c4c3d9cb33192a69aa2dc90a6,
  0xec4fa9d5ba986f394bf10e66c71da4a50d6498e82acc93881788e53c5924063231c7ac9d7e434aab94a28f1869f294afc40a52809f278a859ea39d8aaa4ee531,
  0xf321648430d7869cb4b2c6555cabf0ad5f8bf455e2296f12fd097c8bf325caaf0bf5793e99867a9cb7768a585fd4c4f539cc8097eaf72c9c93a125b95f213635,
  0xa39ea3e60305090a9b87aaa8ea8bc43c53e1e29f33ea6a3a5953545214151914b3c61b4716e63902a38ad31ddb554048caaa46555809eae55f8ed2921e5e30d0,
  0x31c4cd05505f2768f998b4c3c5f2828a32ed3384d7cb198e519515260a809ca3b5018c8ed0f9
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_3 : ClosedState 218 (0x2000000000000000006000000811020000000000000000000000000, 0x88008800000e000000000000000000000000000) :=
  (br 81
   (chk 7 3 2 2 4 12 (p512 [
  0xe3edaa2b4c5265e341132112c5354f5788c72fcf18c87895e873549921ab150c54283472176f45486d2d8e8d90d46457d8d1b33dae1a4b128eb3c2c1d9fd0eab,
  0xcc4f639bc59e66a384d93c9167c2c2792213e1a2b6224cc99e2d1b7d911404fb1f70b1eab18c856be45995e639230b1e286ac542870992fe0e6b84c962a12fd8,
  0xd520e86bc4839aecc922a10914760ebf202474a59fcbf838a3ccceb3b886c
   ]) (by decide +kernel))
   (chk 9 5 3 3 5 18 (p512 [
  0xd0ae2553267aa46395e9b0de43885a0eaa0f28cd754d3b68e4651b56a3ab10e58398ea3a2a3947a968cf1ec86a1056b947745834a328b46e025254783add7f33,
  0xa4e331c8b08b35d36f10835799ed598ea12cefb58886a6c83ab456a6451696589aea1404aa9ae78942a4c642b60286b256e19a85a1c7b09956519aa89546e52a,
  0xce54d0d4750b648aac1cd78c9532a67db35592a67ca169535d421d6952447b27a4aabc428f942d82a51d657aa4132af2a54278b3536116a142c7b294a93c58e4,
  0xa7256a8a0cd1b8cf53504f943adca50c92850e5fabc57952434f9509929ba385bc346aa1b15147579324d87897e408c6873f835adf0e435832d22b39b3bac406,
  0xe952646a953851624aa6c315f286bc485901a39e3190aad1d4f29e87a5947b1afc869011cb934e53245a855e2b2b0c0563216d78dc544352d2651510d43a8496,
  0xd20e57c78b1f2e57f02aaa4456a3a969e263e369ad04afcaec7390cd968ab608f12fce5445160c2d4eeaaed1d6f2ba86a5a3063f5921b450ff4f1e711a58a510,
  0x55264ad438c758d9aaf0f31b86cb42bea4aa71b31de2153b7abeacc6d9246cc751c7cca5422a48c88550a1c8db36027d8a150d478588b1da9512aa10874a916c,
  0x2b14783a1b633eca3a0e95a3a8ca22c7a2bc48090b3ed1f33462c04f1b1880d2cf114180a8410e16bf6396119b532c35f42e361aab0d2c6aafccd0e52b57e1e5,
  0xa91525688b5b887509f6cd2865e5495844d8a9b0dd4bf839f73d2228389ea6aa0d8cd720f2b0b783a1b4722319578b71419e96f56862cf593073ee36252a0d1d,
  0xbbab36f16f98ac2a4a8b4b4ecb7901586962dd7e52eb34f10707e96d7b0617e85338a5ddd5e63d7ca2ac22fcbed7f0241e523254a
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_4 : ClosedState 218 (0x2000000000000000004000000811020000000000000000000000000, 0x88208800000e000000000000000000000000000) :=
  (br 149
   (chk 9 3 2 2 5 20 (p512 [
  0xf9cb0b0932dc5e859e3073c8334669f60e7cafc7caa484aac9dc6418e935f992a0c2d2a1838c95ea0c2c67a2a5fc24999262b4cd78a83071da78a128cc9d62a1,
  0x2694b3cf9849298a8734cc7295a99a2a93a4e0e1aa9385893a53077688b2ae454a5a9c2c4a62a3fc24859e3076688b4551b1d694a2b09115426a6f918ea38c75,
  0x4a25b114f4ed2aacf53431612c11014252157a964e18a7f1275f33e3642d012167b119a69e276a5b1511590901a5a9450e167ab058eab0e6999aa33d1618d321,
  0x679eaf1057ceccf51e0e2aaad254ed3e4aac257e254ad2fe3251c83a8ea0a32bf85832a13191f25f9f4f2b1115404f96a8796294d1af154a9094548aa544cc85,
  0x89331e0f5f1925f8c54a46a8eb486aabf8396385d04294f231440d151b21288a167964888a0285ab4e53b57e554a1a12bf66cb44f93d51c555333155a54a7e0e,
  0xa489092951e09f2de0e75a2a2b6c355217195fb342955e609554657e1e74b3b59221288d2ca3aaabf464a55b9e442592222c9a697e20d822aa90c2501679097c,
  0x1d635642950adaaa968d8164d784a1683a32ad3152ac907c9f55a769aa355294250b1dc90a16849f69222285ab6c2109569493e4fb5550e9642e32bf10b5694
   ]) (by decide +kernel))
   (br 153
    (chk 9 3 2 2 4 22 (p512 [
  0xbd3486a8a63b068e28a789f6d53d46b91b7da4278ab5f22fd4716fa3beca7c6e7618e24515a3a9aabc2dda0c7516b290c2de632f3b534edaf94919f533b63f2d,
  0xdb0a7a80d9dae53475a3260acea5ac73b938ad8595f52c4f91643e1ca5c9c6697f0b4668e1223049185a334751bec6b98e31e8aa1aca21a6aa0eae17e8cc54a,
  0xaba4eeb50c64678a3a9a7252e8e17e8ca8f639da5220e8eafc8ed7e3617e9aa3a8ad8e4e27cb73accf4563ef10cf3ce6a33e523e4c12a479abc8caec8699e19f,
  0x93abe17e32963071872fd213260e849292cab55d22aaf9d61ad7ecd24f1daa863c9c42d9ec96b8a9946bf20c4a9caaec548391b41f06cf2774b0eda5c9c4a51d,
  0x2cf19f0b2124893ebda8f279d93133d278e9470cd3b6cea7a8f0b49e2a4355d2a432b54e5808a3a2d6e19ea3aae4fcec27e764266b274a6968d8b7406bebf11d,
  0x690c1c869da79a0f8713b57843c3545939e66263e94d2c84d7c86ab31b4744f89f3cd0e57e7b0115f0b0a9a53472a59e4f8b7c1d4f51d3185a4e4266a27d5715,
  0x159484f31d
    ]) (by decide +kernel))
    (br 143
     (chk 8 5 3 3 4 15 (p512 [
  0x219a8abc4f30fec94da84a38a9a6ce34f5aa3e8ab435095653d56a424e42aeaea398e5d9f72107da960284b36160bb7c9f76349cb0c05e621ccd4e4c73eddb2d,
  0xe3ac7d4fc3457bede221ccf10f271f2455e249df6af558f163a542561a7d99a5648490949e9a76becc9449274e480a1b4b212a0ac484b355a26443962ad455e,
  0x1a0ad75a1df6f118e8d8d716e76a1a6b9e454e3687236a56490d7899a2b515505629b24284a168da4e3ac9ec9d3929426da120c993f90b42ab456a1aa9648599,
  0x42e8efb14a29715a09f6112c529541212fb192a0ab64e28264a2485bb50d1f73d2429e962a5992ad8d8a9c2d433e58eab14151e7a166cd19a5893b4f9614cab6,
  0x21a87194ed13e52b8c80a16891d63f84fac89f29642ad04f9f4a52b6133d11ba98849e73b938cd3ad1123cbb
     ]) (by decide +kernel))
     (br 147
      (chk 9 4 2 2 4 19 (p512 [
  0xa2ac2269b092b5071f66ac65e62365f993091aa192a3a54cd5f8b333d5b0d9a8c946464901a09e2991475f9e27d8e91d46c67c1c86bec24e0e435f73b3cddaa1,
  0x9a6686b57c641267ba6c242cd5e75a948691e2bc7355b0676fb28ea4ade8086541d397884f3accfc65f61f6cd33cab2fcb10c9b2a561233c932ccc91cc9535cf,
  0x639e36b17f2d0d52b59e3c94a57c043fbd4cbb1e578e52b632474adaa919638c596c25573b0ab2c719a6a6a2cd4d3b498c35014d68e3acb352d2d58c59abc59a,
  0x649072c683a0c3d50d59b3c7595e2c4cd1073d839ea9f788811065ac3f51cbb498674f9093c4f544686ad0834faa420d9e2ed3ea3ac4af5f8731e22fce6638dc,
  0xb0929a88c654141d922caa0ab2c911130a79a59419eaae5af3212808e39ea420fc9f66a2227d4720f3d21286c84759413f9821c639a0d5a3049f52883acd5295,
  0xf504f18d8ab71cd4599ca28678afd3d4659e43475a36bf4653e152cf1d68da7d9259d3d5049ec6c3db8d571d23a4056b2b43554a58aae322c2a2d2d21055ab69,
  0x4f88acb53121b47146cfa5864b3d5352cf1059aaa5a9340509a1891719592424058e76d0d0952d57115044c992788b2d64b
      ]) (by decide +kernel))
      (br 125
       (chk 4 3 1 1 4 8 0xd75dc5193e5fd8e5b472a667a964fc6d3b (by decide +kernel))
       (br 161
        (chk 7 7 4 4 4 12 (p512 [
  0x516ea7a028764857d7c7c9014a4f9a7abf4115e51a162950b23d3b4c9db2d559091e5291174f0778695f8490d425275712643b1d0b5f88e9762ae9290c35e31b,
  0xd2ce2dac6aba3a6154d57856c8460ce546485921522b546ab334c996d0451863c85095d8ab31ca39773ccb555b1afc42f0ea29da15785a1b212033d212afa1a9,
  0xbb15e614af558abb06b3aad464e59b2
        ]) (by decide +kernel))
        (chk 9 6 3 3 5 19 (p512 [
  0x84da8ce36384cc34a157afc649475798e51d7e31d9b3b14665d5664c6e172d28246541438cd50ace2c4c95d8b699a90cb51920d5e27b0948485976c94b676f3,
  0x3e2a2b61a57c9e99ab7166d728a6bc34f931e767686b9ca9c95e2b546548af28d4264d642e757559922ae832114215343a42ab63d9c54c3790ea32bd42cd1364,
  0xb71075b97e14247d5c55d674f8c95310764a4ce3afc6d0b216294e58cb1e121c6bf306a395739547145a3c453e1fd2624ca5a836751e7b0775cec28d5a5f8ab3,
  0xeb380cf63623264d050d2fc85b3cf14f4f53e5119091951c6490d5f90d55a7a29666c06bf1b252114b31ed5ef1a2833e435751c2dc9333de2729930740672334,
  0x1523553e6395720283d2ccd1ae83a52f1564b997685ade41e9f7520e86883aaf014a57e3250742d2ae51aa568b7498606ca94c1d0b4a8f12ad62cf0c95998a2a,
  0xe21ac913186bc54122a6b9f30b0b148616789eb1910dab96543501272a0e1f2f5f18e52d413c4f50f301519594f48ca7a76abe794993d2027cd04c952d3d571b,
  0x665d5425fc6483bc54ba79014d44a60f3126b0d1393493e679314761a8cbc45ba96518954d52978941515394a5018ca848ea5254cce4d55338e128093586b26b,
  0x5bd0427cf9a5ddea633d0d2529a9e50b2172113586a0e23ad567bc41630ba0a6a4d5e264a848ea6ab19261f4b727d0143531a9afeae42c9097e2fea6c95dc16d,
  0xc714555a324659a3e85fb0aed38d9d17ecd90d048a8ab8c94264ce42734b4653d17e244a93acaf
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_5 : ClosedState 218 (0x2000000000000000004800000011020000000000000000000000000, 0x88008800080e000000000000000000000000000) :=
  (br 154
   (chk 8 4 2 2 5 23 (p512 [
  0x74e59757866c35d6435416bc6c9989f13e53a388dbe4eb13e61bf6ae152fd9393b3cc5551d265563e587531f23ade2a09a69f57b8c558af27c5289578a65c6c7,
  0x9f77073559e7272f6559e24fa9df629c3949f43aeea7331fa445e643501759117d97e2acd511f013c4fd4150d4fb4c5db0e61e8e5ec4fd1d295f89999d591872,
  0x7d97e89a9dd7270c949d76758fd80a3b3924f57172b7a4e768f10a754ecefb88893aacb982c8478a024f9231e2648ec435e264a7dd63ae262e45d95ecf0e6bf0,
  0xf31e6b79aebb29a157057d982adaa627a89bcd056b8ab1864fdad63113444ed98a9af322655b5d5b54d4e32480bee7613f635353144d7e678f11f689afc
   ]) (by decide +kernel))
   (br 99
    (chk 8 4 2 2 4 19 (p512 [
  0xb4d570b1562aca51fa72be4f11565394daf1316e54962335223e50b4c8bb34d4a20d3145420f31454b9a9a1afd2be85be53e27c4193ebf4144e6468abc52ae3,
  0xf2769825fccd069f09b5f83b52a489129095e5f91e80b4c7ec14f64382fd62578c17e9ca80b4d3e0a69f21c43b0e5fbe4e550927444d5aa688a6c4a9fa485128,
  0x8a54a64b91a6a52a65cac47897e729fa53a542c4a97894a1f442ac5425060a0be73095392ccaf46d322028d9fb053c478c8536b71fa8d8769435310e663f5631,
  0xa91f2789
    ]) (by decide +kernel))
    (br 144
     (chk 9 3 2 2 4 19 (p512 [
  0x22bc854b5ae89842e0eaf156a749c554c94e4ce3ea545ca369f19a93aa5f619ea749d4741dd642d1127c859624f972fb216c91572d799051f71b3548daadf2a5,
  0x793e7c9093e54110d67bc49db4dd676a26156f93b5ae20e61d4c8295acf28a4fcec84a0a99aadf60ed445e27d0f16a9da952f6356268893ead0fe69aade6a727,
  0x5fa1a859a698a92ad1d6cd4c9113e5050c9799e23355a2b5f30755cd74d8cf1aef342c3c55a55be430e0e85c146795eeb4a85d4145f99e9927c82c9df6a915a6,
  0xabcd74d87f49cb3216888a3a8a61c1d11b382550d66af4a8f12ac2b64e998d522722a1abc83bac5baed2d1625b9aad34fbcc5c8f13e55a8299a2b4cd79859428,
  0xaaf19ef109f7cb8e0a952664153b71a2615f0b769ca1414a91246cfb4d3c4355e25fcf46acb454de2ad7c8d727da651d0775a6c6a9f23956e6b856abd6659c72,
  0x3893d6d5385a76fb1477cbad5e2bcc919e32b4586bc466bec839e2325557dab47daae2224efb35c8d91221df70b76836a7ccf0fef94343ed5659bb47daaa869d,
  0x8f07758f94cc83bac3557ebb1f26a95a75abdc628eeb2730b3eda69f1f27884f956a3cec3f9d6f95f8f96b8a993f1b13eeb0fba6b059e2163957e788ba56be48,
  0x96a86ad3555eb317b57966eb0b7629ca1cd432ac85de55a21612ab4c598be419ef9396362b456be4e58582e5272acda56abc82c6df624efb5d96b1f3471f7272,
  0x7db94f120e769f61e2
     ]) (by decide +kernel))
     (br 74
      (chk 9 3 2 2 4 16 (p512 [
  0x8dca3aeaa13eaf3ae8e4ee53072470b5082bb8cd71cd5613f0742ce30e357ccc85d0e0a44ce31db0b0a96b94eab35471a1676a7da61c72742c8594e83b4d930d,
  0x89fa50df2858849875552c9190b4a60e67bf48aa36f9162ed328833549f3c850d5e99c8c4195e20dd6cf0b33ae7699a7de220c65395271ca3954e93afc4fa464,
  0x534b31fe362be66f9838f315678a366b9c6f98a91b394cf49c2cdd669a9c7cb5e26246e52465f9f6f934e1688847c4549648f13f4b68fd4cd06f982aa483a528,
  0x455093f5cad30a3c1de28490721267cecf32132921264c45ca1e2af14244d5abf1094567aa697e3c55aa77c8a394e789736791bac7d8f130cf33947e95aa689b,
  0xc59b94788d5a68a12c4fa91286718fe3f55e9f4e47d9e24f8fb55ab6363cce3156fb2ab0513e569ca9cc6e66f915a27cab7e8fd848fd2be0a44d0b4e5da15f0b,
  0x744c61afcfe3f44fbee36276bf46e661413560f231fa48e12fb42d5ee52ae5d50955e7a55e9a38d5752cd78a8f10f183bf4fb42e723c5392730b4255a41ccf2b,
  0x2772746c3f456b5cb957a260cf9dc1d138dbc4aaa47091e2ed16351d0b57c143b5097d8c9192b3a9cd
      ]) (by decide +kernel))
      (br 124
       (chk 9 4 2 1 5 18 (p512 [
  0xb14e5559e9d8a755beea7331f63ee52399e66a9c64f4fd1e72d0c57191f0511e94beca9a96b38f39e9fa31aad5e10785e5553284fb2ae364f4fb27691a9dd6a5,
  0xce799f62de364fa96b14f55b2d1e621d051e2eb44cf30a77595eaf8eece4752d0ce30d3b71c153e27aa72bc569e69da7d7b7d844b151b558ab96e839426babd1,
  0x6744c43986b316684ab46a95a9f75cf43cc859e65d578eb3ee361b4572bd32415525b8fb1d6bf1e73d728cf27cb735c57a365dd64ab1232ace33189e4f96ebf2,
  0x1f4fdac83ad5afb35cf146c8dadcab89846de29199ead58ce42ad8538e2a7da0a2ea9ca1307a5aae0a16295af12fd09414cf2a659b5ca5a72fb5d8f310e67a13,
  0xa9679d0c578bf5d42b6a7473945358655beca3b8e362fe2b412f615b414ed5e679154eccf4c6ce236bf3c446e8ead4f93b2465fc554eeb078c1ceb56afa7e8eb,
  0x12346d4b2eaa5bec7187895a72c1e9622ad75d8bf27d0b38e362471553cec52dfa0bfa59e30755c789c6b78dcc44261655c9f718bf2dcf18d
       ]) (by decide +kernel))
       (chk 9 3 2 2 4 18 (p512 [
  0x76cd26de296bac3c6769993350c9dbc5d62be1635e5aad14e859626ba0ad34f8cd3f4c1264eb0bf7887526c8f7eaa483a224451d998fda1a5a9f16262c15c70d,
  0x2666aa42bd55839a6898f134c2ae7696b5caf489d6b31e27585fbc50154913728ed85a655a3c5450a978992af10a729da82c2c9da8e669da20d1d444edaa9472,
  0xe2395013c485bb499a1658a26a117e8f1fa6ba6da621d272770716b2d63c50e4f998cf9d8e596d9d7b186b37589144ca726c3b50b50a1c5fadc2460e7590b3ae,
  0xa731d1e7151d67dabe314ad949298ec267ae50a18997e24e39c1cab35d0a2fd9a49c3a8bf17f495664e8a9668dc1d13768cf396022924c883508cdced67072a5,
  0x67ddec75a527dc6d7e17e8f043bed7e598ed6ba845f8d550ab4759ae991d65fa6c49cc34edf63cd9269a9e264a4a08bf5c902a2c1c4e6468d9e69da52fd0bf93,
  0xa3ae46888fb9486098a5d99269a9c69b5c69adcf24b4ad28b0911f4919e4386d6a8ed3ad0221cb71aa43a85724cd3f070d39da5221cbb91bec3f9a64393e34dd,
  0x4cd72c65aa18aabee768ea470913d51d417da164b4f13f4ed6995551ca735d073c55e3ec3a993072dcd78dc14438f330d4e23657922f14753e4ee1289bac7d9f,
  0x4c69a4e67bec609e68e8fd2966aa4e7ea1c7da46cd57923698ed13b78ab457b36730715e19f132bcd37ea3a3b5630b06f34cfb2960e8982c4cd78c1e7685c6c4,
  0x11d3
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_6 : ClosedState 218 (0x2000000000000000004000000011020000000000000000000000000, 0x88088800080e000000000000000000000000000) :=
  (br 133
   (br 103
    (chk 7 3 2 2 3 12 (p512 [
  0x38288dbe54246d7e404bf1ca8697f23139a996686c14415f2a151a330721a5f9ca202f582856a8c58946ab404a11eabf4165b271a30731eedf5327e669d8fefb,
  0x91d8c82c6c91cccbb20a80c6457a3646d2b21a8da473
    ]) (by decide +kernel))
    (br 95
     (chk 8 4 3 2 3 14 (p512 [
  0xd122f509e3ba62fb4a8c91c67a9f77721a7daac3bace51e56c3548c71a7b1aaa64bece351e424145da8efb4048698efd1f72d0c14c451c85f76f53c83bd53f27,
  0xdbe49994718e86d15152ab337e9f32b15ab796f555f695c843ee6209e3bbed0138d021da75245011ea57946e30912852651c1d8e5552b51cc72568697721e0ef,
  0xaf28cb7d554710aed066d4ec6aa9524fbf476c551b2369d8f540666c7027dbd878
     ]) (by decide +kernel))
     (br 79
      (chk 8 3 2 2 4 15 (p512 [
  0xb8f9c3d3cde55c86c9d214cd065cc4053288a8c8d9c74f0ad86902af648555639395f8f7d80fd5e63a9e809f30515efb508ed1e6a49caaf1ca90a8c37b1e3307,
  0x14fe34c69956f52ce6b8d38aa638f6394f56cfb1a67da547da8c86993c7a9f051097d9e6304fbc7a9f212364a8eab125acd57c9cc7849acef94852b5cd47236a,
  0xf53e4fb58e3c2c65a8ca0aa1abc39509485561076334d5e32666455218c9492c5051a63cc86374f21a7da362ceab434fb4a90d909214360a20c5cbed2d17259c,
  0x3ec16da699986a1e4c5f236b302eb3915aa9f6304b31f2fd828a53e64218e61214
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 21 (p512 [
  0xb14169962a946e9e0f6729dcf51fa34eaa58d3c1464c94259a1d4744da6c71a67d879b4cab53cfb438fb38d4f5192d3ed62af186404d725b0db78afa7c164e8f,
  0x7da8c7da96822259228c8aa0a60a54799f683a671ea7c855f272aaa0869b1d0d968c1728d7b1e2a1de3634c572ad5e3955710559c8aa73474a90e2e676d3162b,
  0x3f69f0510595aba868f3969594edf6cd202839fa7d8c7828ab1828ac34b3c7a9ea31faae99aa487dd661a156c74ac7d99a8289d47c7947a7ac45343f7d8fb3b4,
  0xa8dbe47ca92a9b94569f7219cabd0f070fb1f69544c7dd1c5b1074f0b655b1cfe1e6d314286a12fb0f33f65aa0a0e15741a79f687132438fb868c1256c351f1e,
  0x9419194ac999ee46af15ec74d84aa42589365090d2cd924053248d86af51859b4c285a6919264d9fc369da868b32a694a676f398fb48d29669214362a3f430df,
  0x30de44a3654a7254d2b66922588252a4813547db0c76bcc8c9f6cd4aa843b50d828953b5623cd9a434f930e36728c98a9053ccc93ec3f90a655e2467f157958c,
  0xd3c15e36498b946c919a67f1214a5a69330e9e6383ee429da469599a6f3cc69a32911f63b98e958834ae0a66a4220c6b588f56a8aab4cfb79a540ef053ed2ac,
  0xaf55c5ed533e52969d54525ca959f3230ab504b91727f69d9d2a2ac95bb4f5257410fa2aced2e657554656250c2cd72fd46e0a2bc81262598af558a540bb4b99,
  0x7db3e43d641dab19687ab4e2b67484b09eb052aa82c4c2850f1b102d196641857a18295a634d6264d64959368cc847ec173eaf0fd729f2284fe46c
      ]) (by decide +kernel))
     )
    )
   )
   (br 145
    (br 107
     (chk 7 3 2 1 4 16 (p512 [
  0x8be4c7395523e6134f152958f93f89521c769fd8e1224cd2c639dab110778a2252e1295578b344d3918f09222a3cb6be2bcaf92957d9c53487a7b1c8ecd666f3,
  0xd8e54368e46c40b950d518b931c3e4511f4fe639466792931e72f1af8cf0a33910d5998f1b17263b955e848579cacf3e4c799c1ca5966788b31ed8e15b337c87,
  0x4f5f286d7c33d6354d1b5d946fb2bc9
     ]) (by decide +kernel))
     (chk 9 4 3 2 5 20 (p512 [
  0x7ce554dda2dc59d259ac79c85b9e77959c8493258d6ebf0b726d4d6ac2fa764da9d5bafb5ec70f6a398659d532aea751f1e3354b5fabc52d4d435e284b3e5707,
  0x6c2a52a809ea628f138d5a3163a15f8f0fd22a0af14cd4e3f567236a4d7d331c67898aaf5bbe40f7531fab957a362fa3a936875bb947982c4fe852bc95395fa5,
  0x7cd8d551f2768b73e4e5295fa29b4b3f5e3412f23f54e718a7d5eb646d7f3b23a34d6e528e38d8f978cc4a68ed534de335013e50d20aed578e55fccd8e44ca3c,
  0x84294afd3d51d7c93134c9dacd4d86d14519fa788cf2bd92a68b71fabea1aaf7cccc2055e5c8bf2dc5baa65988c5fa6e362dc86a9a6ad545be5ccf99b9552292,
  0xe54caf4386f2b4cf3254e425318e8489933314f3161a8e1a1863ed5f1b0bf8d8a5578b712aaf28d5556a3a3f67af91e27e9c6ad91b166fd34e623e6530d1ea8e,
  0xa57e52daa78abc22e76c1936488cf998a11dc8b26cd557adca597e394f93c66215a99bf4f1a2b4c7e99e5649da66bf3555e17f3323a64cc5a6a717e4a4b160d9,
  0xc107fa9916b78da144d95e12a8b304a32be96254a1136b742ae5ca17f5760c7897f3b1423957221d5a2e4b167ccc26ce330ccd9993bac94b3eccd3f466cec66c,
  0x4051d8d94b1fb3d163295787722ca5abe66b727a2a71b42696bf7c8bf2cc4c91b4dadc84abc5b9aa2fe3646c5b90ebf6984ccbf46ea6cf5186accd5f4b0a4afc,
  0x976650bb32a1c99a9e1afb192af9e658e8a12256bc4cd8da121ac7ea7b473cc7888298a56bc67b4b0f2949848dc74848fd4768a22caf54e66a714b7ea120eead,
  0x46d331464abc4ad4044b60a899054acacaa986e52c6176b112a4c
     ]) (by decide +kernel))
    )
    (br 121
     (chk 9 4 2 2 5 20 (p512 [
  0x26ef9f0b0b5da60b1a88de69bc4ff5f13bc7abe5ccaf57ea2544af59a7e0f2b1276b863a0e7dd1d3b3f8cd4642aca0c558e83c9e9e11159a42f12acfb2eebf13,
  0x2aa69d7331976396e7f2be34d6ea74f98f3147e92b4f49c7698e59c93b252a9ec451d464b094b2c69eafc25ae59cc92f6c3a4ef1266554a5bc4c90c9a5d068e3,
  0x4272959a6878d1d66b386395e1feeeb32ee8ed36be424ac8f156623152ceacd369e51c59a9b5f484238fd8a8c3a68d33254aaf162a29c6b7538a79ea90b1ceb2,
  0x1ca59a8e3ecb34653e1fc8cb1ebf490fb57abef9838b14744862a80a7c3ee42a4a6a59dbd5f24e49ebe4e5f30711593a0f336b8c729664b94f9a7cec3f4cd8aa,
  0x94e405aa8e8fd3eca95891531c72a424469a7596683166fb21258a7ad3b78d31ea8cb1c789a6909193f50963e3c99967b7abc84bed3e464fbaf8af324419937b,
  0x2c78cce224453d84a7e4215e18e9f699934d15a649e25359b111e31d3ae6b270954f450a32c7474a6a33491413edcaa4d9c4471e8a966425114fc864f430c799,
  0x4478c76ce12b154744ce9a8ed244551157b9552504fb51c7899288a135f1451e483d05474452a22307425154c9073ed45444b151d4aaf1ae14f5f2bc49d060e5,
  0xa39667ed2434e2280a12a4d76b20c652c1cfd29b092128aa0e19c99d3547a4915aea3ae59e91120e99a8ea0a3b4966827caf83b9427d492be0e84d340fac972c,
  0x3e4c734d42648f913d17df2f132472c654ba794f44488bed194fc1c5cd074f8c7a794d41d5e57d4d51c5ca8e7ea9ac7476ba2f341a487da134d51d1130a39612,
  0x6b955242ad4f5a653521395f6
     ]) (by decide +kernel))
     (br 125
      (chk 9 4 2 2 4 17 (p512 [
  0xf8382b5830d1cb192b612149a8e9ab4c90a6aa34fafc5f8bf3ad8f4f9634cd8f72c1c29d8f4facc86ab620f0d1ca86a0456b24268f32129a59cd4a54fabe4f3b,
  0xbef9a390d44ca52321d7353b57f4793ccc698afdbc86a32435d6cf999330766496621a7c9eb334271e4cc42a96e53e57e9f0f94353357b3c49b1e67d1c4453f5,
  0x70ca55456cb6de22d53c38d73ad4ecf19eab1822fcad67a0e9f1552a45f8a6418ad869538767cd4afa0ee520e3d4c11eab109327e1a83ab45895aa767825b3e,
  0x272368994d15f21828cf3acc29da3c50e2c4ad284bf7c8b1adb874a5199a8e56bc6c415a386c9e8f4317744493c7853d4d831264f9110a641c3437be55e47679,
  0x886c14e521a84a364351bbbad7355786d3044fa9432a268ca0a5355b6be6abfa38e528ca92373120ac106b51a7c82d9caf93ed70b9d6e6a10d3dd34c161abd57,
  0xe70e5b6be2ef4b8cb3e6b472ce5d9868d956434152b39a8ad7c95f86c6c56a7a3e5d67ece59f1323251642bb85d4360a1ec5189f2128da1b4d0f731af9d6bf9a,
  0x9ec145644fa73214360a4e4cf7c8babe57794d4ca998628cb31f2bf24c7f4f905292285074167294be4ed678c16b8ad35e1a07cc15835d54b4
      ]) (by decide +kernel))
      (br 137
       (chk 9 5 2 2 4 15 (p512 [
  0xda66a3839332230720e26a571a5465d8a975a1ac99384a95aa35594b11b5452b758c5a66eb93c150912b1fe36102e551856c6d337cc1d421bca5a8c7c9fe9ecf,
  0x8c989e22d8c2bc4c1284fe83b5ebf271fa115927c886d543797ea892b52d67998a79cc15d68c824cc9829225f84c57ef9394ed3fa331b17e3b55f414f92fd198,
  0x959266498e72a841927dbc9425bcec69a3621dca649479098f315fc1c126618ff476ba0e4550734d47a7855b05111464456f071022b552eb5f861c151118288b,
  0x264d24f99dd2c3fad663a42d3a7837a4cc328e4752b3fa431b11d4255535df222e562b4f590b4ebe1aaf9484e531c3352a1a6b730c5b987333ed54c790e30c95,
  0xdf272cf5192766189dab53da58b624e0a699fc1a73d7ca1a2dcc31a664b042ecd33faae3bcc5fa15af99090d1e2f999d7c2dd5746c789939b18e729f38707a9e,
  0x72a22554eea5d8434
       ]) (by decide +kernel))
       (br 107
        (chk 8 4 2 2 4 14 (p512 [
  0xe2969395ef10a34aa970d4ad921068da7c3e696aba374f8290d324f10ed3f4b193ef149b1ca59064359220cc99389350a8ebe19eed0e531dda82d257b406333b,
  0xacc92be962dc5694b34e8e3f6a6f17c9490f969d5652254d388872c45298cccc5191b11d2711651d8d2a429ea24c58a2a93a7a33d4683c78f918e549f29f2de9,
  0xaf0cfc988ea4272b3ea633f060f118e8eb3378af4156f4a5a65dd871b0a9d2d9e19e0f8e75f93878d5c435293fadc9b698a1638cf61cd357cac4
        ]) (by decide +kernel))
        (br 131
         (br 80
          (chk 9 4 2 2 5 19 (p512 [
  0x3abd391478d9d6236b751e961ccc342945236b727d521ca3b6c6a6a4ca793afe821fb0d46c40ca49f11b7ec142089f75a0a956489b29c1f2e52a57e57adda72b,
  0x578dd2499c04998c33e637591d654cc35799f39828b720a599e252a531b2ab27163939ca84cec61d1c4ede26acf43c52746e0a7ca5339af92724e5398f5f2969,
  0x75cec7599f293e6aa27ccf46cabad68da66534ad51e929cbe449ee6516929ccec54ccf5fb3624ccfb9ca5e251d4b0333d236f91871e2a9d8e66a594b1fc95579,
  0xa7a9308d92695535e2cf046ce678a4d7e6395e82a8e76254b3a7aa5d3c2df0e678cf29d2aadc142fb4c1e69a4f59582a7e66f916354cfd8e9572bdf21d67ec74,
  0x264cee6259419325fa34c64a0b3b425318e84cd514257e69d56530d2a66193e2dcc3186a327dfa5694530cf127e62678a3a3b7560e522b4d39c86acf47293ea7,
  0xd63aa42a7551e53e6484f99ef15655f2b3052925699a2fcaf28dd62bd052fddb551daafb9424f49a9b25099d955524a4aab0517e769e2518ed67cee8e2d651de,
  0x1ba9b2451bf6763ac205d67e8fd8dafc67a8e3ae506f7e8aabf491475013956e149a6bc49dbf53ec720a1fd4e5799e2b47d1fac917e518a37ec75ca09f9d96ef,
  0x51cd315f3b13f272529c8a32bccf9da4ef12be60caf29e7669bf4579d6ed09f998ad8ff1b51e822b4769d73d19ea3266499da578ed2c6b7399453554ebf1
          ]) (by decide +kernel))
          (br 157
           (chk 9 5 2 2 5 16 (p512 [
  0x14752929a2fc7d2a6c25ae62f10f2fd868f128f1b1e28dce46794f272eb291fae50723b4ad789fb0da490d27cf155d7b0814fa52eb1278297eaf1d657ce656c9,
  0xf9aaa7ca29aa5c92795adc1e6368acc57f412be3b6aa598ed0d6bf72893d8d4d18351de275ace92628eb394bf31ef719232849fa9c8af9e4fd1fb7b8d87b2bf3,
  0x2b9cbc4418de53d4e524f94e4b2bf463c9d3e3f52b49d6e09bc7a7c379f35f0f9a9a93551f3390c73ad272b7888dd2449cd63eb943ecac8dbe47a95f59cd6584,
  0x57e52d9eafa4f552be5566747155a58a92fe4ea7a8eafa48938df6322ceb19f63d0657d667aa7c57b3e562db630b72295ec73d4668af76a8e51df263acc57b0f,
  0xcafb1a9e49c931fa54b3c57ad65ba7c33e8e76acc3c926678adaa8afa3c444f965a3cc61a1ab4d0b141922cf0fa98a369f7c84f96ebf33c5f9db272f2c0d7c53,
  0xf7c8a9be476a0327c684fd1d1d149aaa8e889f333ba831c6f22e3ca998f5562c4749fa5a4eb37e81f31d2b306aba8c58c3f3d4c14f9275ba0e7305127c796627,
  0x9c34c721a4053e5b9f227d4740722792f2292f54ceceab99e3950dafdf431ce53e4f3311472de1a948813949524dda63a0252df35509f4761a2fe562c5da8089,
  0x4
           ]) (by decide +kernel))
           (br 149
            (chk 9 4 3 2 4 16 (p512 [
  0x6acde210a52c152150511548f15051b0ed3c4aa42c14a8aab114a93346c615497893d3f6730534b1123741b0834d472aa2af13f61a23675afccf2bca0cf652c9,
  0xc454c93915210c6a73eafc5c9aa2bc9178acd3e13eb33145fbac758935fc9c62a0a5fabd87410fe5b873598c5578bf414810f290acc72b163617ead29c629225,
  0x4e2527f49da630c5f96ed3a387f47449d6ed33167a46c63ac28318632bc437b4e735f17e1fc4a4fed30eb46d273eafca3abd6e20c41d4caf1bd4731e484f5a3b,
  0x70530e93c448a51d113e6429f5f891264891d4c517352e8e3fa7d5e14e5ce645997745a531b0ed8d9fc59d163fa4f5129a86abd9ef10fd829e214a949bcbf8da,
  0xc49d2146f027c9f493a427cd557e46c554fa59d25fa187770af5c8e663d4e73051213e98f51d6e51d5ed3147378c354dd654d47459770a9758a993a36c318e18,
  0x1f23e9e44f865c8d4ccf31ea68ed51d093f63a3ae223b549949f3552e651d537586f20d1652cb9c6d27678b9c6d2116ebbaa6eb24293bd55e51
            ]) (by decide +kernel))
            (chk 9 4 2 1 4 16 (p512 [
  0xf0552d3f53638b6a12bf34cc7948fd2bc405394196e6983ed550da3c1428d0612256adcc3a7bc48283ea2d3159caf67a9f4b28e33e96c38792974778a7df333,
  0x360a2b4b74151934c8689327cacc86968cd1c2b57e649458cb944fa3301888bf2bca6bc4f528e4f8bf78c344168e7299251c95355e280c45520f1404bd97e62b,
  0xc790d56e369f53caf1e2e36189cb250567c9c4f96daa84faa74b72a322365cafcaf2721e53e4abc4f517e579d629295648bf5554ba38cf51ca3a96aad45494fc,
  0x30cfa3967aa29411caf93c479988798691d31e52bf0bf16787afa9e416b67589eb4cc91e2989a71128275bb48d9224f88ebad1b86a42bf1d686c156e46d31484,
  0xb0c16e59d7cc32a6429e6829e90d3e4a398c534f9a0a7a794e5e29f0f1a4a4272c645be9669abea3929528b350467b2e7ec75ca90a1ac90b1d4ebe116b731c9f,
  0x11298a029c87cac63a2453194adc51cf94847ca43395b99e9ec145799e2a47ca1a911d494b3c4a59e93a38cf0c57ce5c58ca672f119e19f474e49cc16be57
            ]) (by decide +kernel))
           )
          )
         )
         (chk 8 3 2 2 4 16 (p512 [
  0xda568ad67a7c8099a82aa656304cd2b64221c9da7ca399295a3646d869d8851b4a34fc152a52c3a8a928ca74a99b05283019a88c8965ba237921d3572afdd727,
  0xe5484f18c92d4045cc838290596c34e550b3c519425488f2656e9d8b9285da0ee80adccf568ed334872963c505bc90f7350d3e29cb714e772b480ab288861c15,
  0x294d0d8b56c448fd18e5bc3676618a95666a404a3aef052c28d96b4070e4f50520a9f69dbc5292a2b60226a95c158752de214a51c14f141820e569f3965a254,
  0x252bf3
         ]) (by decide +kernel))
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
   (br 117
    (chk 9 3 2 2 4 21 (p512 [
  0x93145698a508bf54df3090ad5f99b0d1366299b055b877be4fb4143eddea315a549deb7528ad41482cad351227699a3e55abf13d4350e61a6b1f53c8c29e0ef3,
  0x3f5915acd86a3210e8c9923ee1acf848c333c8714d84aa28ea8a99a368695977b9421e127cab4cd3b495c657e21a95a542e4a93ba6ca321c8da1295afe0a354a,
  0xa304b32f690abca99a6bf8390916372966b7a5652d635be12788a9214813bce3a289926ce590c1d6e4251f58d2b679213ed0541c59cad872f11f5793123669a,
  0xacca91528f779533bcaf24e41cef428df0d1662fcaf54c14475de5fc256e8f88fc852d4ac3694a6a9ca8fc25151e3272c6a1c6c8dc659f3b14a394a1c7e128ca,
  0x519456a64850d4244199254d5a650c9a993c20eaa64a72af15e6aa4404c9ce1b5556a9df60c382a7b770851fca982a3a8ac9d0912184bbe56cf0fb41c4a94266,
  0x921a77dbd211debf1de909ca85b59530c982dbe4eb719230e0a9e9214d50d24515a391d23a9aa4305939475ac3e6ce569de5452950c34b39deb5c263e1930547,
  0x3d7e2fcb1c1c4a60f4720e5fdaede1f6284fb57acc5ae13678fb0c5992b1ca90a574754d5e334a9ca4f12128e9f32b46dde2de29c871fea70730c3b8f31b5f92,
  0x21a83bbcbbaa65661a9092d25690c1ce546c9597290a3672e
    ]) (by decide +kernel))
    (br 121
     (chk 8 4 3 2 4 15 (p512 [
  0x90c54c51252a0f114f869c254b9790b14d58ab72b6142861288b3472cbe5ac70fb13da09e3073fa629986ba229f20f2f47da641ccd4b4ab4458e15b072ce3321,
  0x8a221f295c1d11a5877c2c589a709b38b3dbc7e9a6508d3b3c254b46477c450e2163faad0710b41d393f91ea16690941c5bb948eae4989cad3256f113193aad1,
  0x3c60f2b4c55d109445dea09ab42d07959074454eb316688cd4ff2710b27a27d4a91cadae72a0e26cd73e65e2b5114666a42e3ed30d385a0e508f5216d341ca15,
  0x1de5b90b988b152a0e424ab3ec7789f2dca7
     ]) (by decide +kernel))
     (br 125
      (chk 9 3 2 2 5 17 (p512 [
  0x535c56bbe471b11e8da1a425478fa4e16243b5d6747e1615e6ba1686a7e76838d72bd871ae88a424395e86a7c6bc2c27d6f6b90f2d979354250b1830d41d26d3,
  0x7ccc272af35c649669c9f2484f94fb3cbba1aab8298f20a31e869fdf2cf47c72b5e8e484bba8f053f68247cef35d470af57d6d60ec65468ecf9a863caf67c353,
  0xe55a1637927077bd9ca4fa870b13e8590b83d4cadaa66bc8d5e435214243348750cb18593eaf49dde2aaf927b05445278f8953b4174812794ef920a8894b216,
  0xb2167ade97c1d5f4b18f4f963166a5d6509579636b859d2b0b3366aa8285cedca0afa9e0ac30c12cd5649cee4229484a1a4ef1eaf2aa53c7e6a27d0d24ddf272,
  0xc3b6b97777a3f2d21a50e124b50d485097794e21d6f83961618cf56c56c9e9f222a920a84acc829554e49e48be44255544491679e33509f8fb949dbbc4fc3415,
  0x1da669f3215044855a77c349ca42484fd67921b7c1c9aa0e66c445df3e3e5216797777a3ea0d143292220
      ]) (by decide +kernel))
      c0_sub_0
     )
    )
   )
   (br 151
    (br 150
     (chk 9 4 2 2 5 21 (p512 [
  0x2d51a4acd15938e31768aa132729333778b7decbd8bb85a26e514a59a2b2708e4ce9eadb4c773c58e664f93c41dd8e7cd74858f14dd25ae3bcc735cf13ee42f3,
  0xbb7da649b26619ebb7da03230c9778adc9ccf7daccb2ac2c128713202e314944712cabc61a1425f95f0b3ac848fb2ae48a8cafacc348fa16e33c5f2ad101bd84,
  0x85db54d1ae779c6a2dd682f929284a2242d1f7285f90b8cbbc77bd5096a9117886ac2ceb1e26bbee421bd1f1b47d0d77d9d7215c91142c85c85c63bcfb2ec778,
  0x3564280a1210b50b2ac6b5450982e52c6923bcd734c509f6a2c2d091ae554d72eca185a13491a67d9766bc854a17f0b47c62e16759c7913ec4063e1ca7ab1ce3,
  0xd423947f28cc71e2435115fc9c5d9e31f0c75f993231ca5190d334fa45a8493a46fb54bbc26691a85aa728d32fcb13046a8da3e9365fa86162167da853b868e5,
  0x37d8639aebb2cd0106f5999ea1a665fc2c4cd0e6bbec42d8e5b98a5288959c8c8589935d665fa8c399464fa027d915404fb28d095f94a1eccf192529d54559c9,
  0x254344dea809d6e3266319c6788c71d663c8cbf5b850ccf93a46bf518c524e75a65663d5494854a5741dd3ebb10eb31761777359c9cbf12719b066ba163790ea,
  0x938e549e9b4918ead9ab5d7a8d747caf2cea3ded830d77294a49d674d7d87ab950d898599db0b91b4c4256e3ee4249d13728bf2a6bda8aa180bac668cd86a425,
  0xc7dca52c93ace49dcaa992786abd662fc72ccc8697f271cad754bec7296749df65b8414fb5cbb4f1435af1313314a7ab5df72109b91a26c70e563a42a28c92e4,
  0x35c8c99e64b950d1336796f6698a608a31ed230c18ca46bf24e3063280a1a35e46af296a3
     ]) (by decide +kernel))
     (br 125
      c0_sub_1
      c0_sub_2
     )
    )
    (br 119
     (br 145
      c0_sub_3
      c0_sub_4
     )
     (br 143
      c0_sub_5
      c0_sub_6
     )
    )
   )
  )

private theorem solve_goal : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  obtain ⟨hc0_b135, hc0_b139, hc0_r146⟩ := hor
  apply main_closed_0 c hn
  · intro x hx hbx
    rcases init_r_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr112 | xr101 | xr146 | xr217
    · dsimp only at xr108; subst xr108; exact hr108_hyp
    · dsimp only at xr112; subst xr112; exact hr112_hyp
    · dsimp only at xr101; subst xr101; exact hr101_hyp
    · dsimp only at xr146; subst xr146; exact hc0_r146
    · dsimp only at xr217; subst xr217; simp [c]
  · intro x hx hbx
    rcases init_b_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb135 | xb139
    · dsimp only at hlo hhi; simp only [c, show x < 217 by omega, dite_true]; exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at xb135; subst xb135; exact hc0_b135
    · dsimp only at xb139; subst xb139; exact hc0_b139

end OMA.W315_112_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := OMA.W315_112_H1_R1_H1.solve_goal
