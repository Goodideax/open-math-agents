import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_114_H2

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


private def rootR_0 : Nat := 0x2000000000000000000000000041800000000000000000000000000
private def rootB_0 : Nat := 0x3e020000000000000000000000000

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

private lemma init_r_0 : ∀ x : Fin 218, Bit rootR_0 x.val → x.val = 108 ∨ x.val = 114 ∨ x.val = 107 ∨ x.val = 217 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_0 : ∀ x : Fin 218, Bit rootB_0 x.val → (108 < x.val ∧ x.val < 114) ∨ x.val = 101 := by
  dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem c0_sub_0 : ClosedState 218 (0x2000000000000000002000000041800002000000000000000000000, 0x400000003e020080000000000000000000000) :=
  (br 136
   (chk 9 4 2 2 4 21 (p512 [
  0xabe5524fceb0eb80aa517a188ebe444d3f61bdd09628b131c639d2f7344c5405de3147c9de7bbb42fb3d5a1d501a78b517e2a4a56196af710a5ac1461c0632a3,
  0x5e42c0509898ed13e878c725ddf0b1da87c244bbdc89be55a137012569ba02f93bd8a99176638ca6897e0c72d626896989f30c9b8892ca622650af72c4ed1124,
  0xa958f2d234468d254a5a4894a9b8098324468986639d65dc6c9bd5c809de7b4161a3bce9414f94365641496a0ae955475aaf0d1d669a142bcefc9b1c829f2bb1,
  0xa36ef859133b6123b6760ef3a68699c2d31878cf235273a4b5314545da99c65ee43c84c4c89aa731315f2ad18e21f053bc7ba0b37748368d34158e429534d0a8,
  0x9053bd1b3a4950ef76986a94283ae8e4fa37051db0b3bcf70d22a8690b44c25a9af746d863e62e5f51d848f72fd1b404d12d489c24f677b148d8f627ca18f64b,
  0xf08558a54d117ae984cc42f60a4c5ee3bc339d65faca44ced54bdd011555ec150a2f4a52a65796aaf97f131362bd4a5ea168317aef3dc6413d52ab8ef254b12e,
  0x87011a2efa186555553202af1a2ef202bf898ef1de82b46567b22e5a8e94f8b56798621ec33d8c74cce930c63986a5046c9d0f61aa43dad5ee18e9f2a67b7c8b,
  0xaa2f55f544a6c2e9e16af755509415173be6e55e56484cf3be26326bd23484d7c398d1425d663976831232da18bf44cef4263ae916a6189b344c3ad884bac689,
  0x5745f98e77a27171418da7630e
   ]) (by decide +kernel))
   (br 161
    (chk 9 6 4 3 4 17 (p512 [
  0xb8c7605394c997a4882837778e8bc3bc9f748c727cb93bd625c69e31d493a4a4ac52b0b0c60c0c5eb6aadfd4f39b3e3611720c9e4bd2d574ec254ce5fc6d46ff,
  0xa557424ab90d8e53d179f90f53c8789767e4c8995b3e51333d2f4b2168ba126791509b49117ada1695879cd5a17c9f18f5706739c5d0f2fa87a6c2b4f52d4c3b,
  0x8c3b5839fa2e131adc3d154acfb1097d93287a54486faa9a1ead8bb93c4c988bf5dc5c95a9f0b2b685cdd5af921267a5a4c467a6ca942ca4a824ca131d4b61e4,
  0x6167da8e5da66370513f7d88a9d28da9a579870167a3a29e4cc6d3f7681eea28b9428dbb51d848b526445d9f1326a4c9d68ea331b176678bb33e329aa2f3982a,
  0xb4050a475351d32d4caa61f1b212898eb29abb9fa1616aeb9ba9e44ceb2ed57a58cf2e50b87a2e524a4c551752d0f474bb0eb678eb4f890bed7e4061e8ea1434,
  0xe212768f59b9de9f0ed77d3e16455f61dc994848abb49eaf4ef8b94f678ef53c5dc5c52b3c2d59f8319e85d2e021de808b19aa5b0b14bc7d6c52a16cf1ea8090,
  0xd4e63b98f1726e9f93263a4e07d1531c4fa9eed3ee1616acf7a8b50a576a5a8ac2e1e27cf53ec5c93f27ea698a522fc9f9bbb6123b53f4250f3d498b3e2ead27,
  0x1530d18aa7222ab17797b0b19e61c0421f534de17090cf3
    ]) (by decide +kernel))
    (br 141
     (br 155
      (chk 7 4 2 1 4 16 (p512 [
  0xb5e8a0c55398bab48599c43535779da909ea7da122ce0233d418b89f17d862028ba7e0a99232c199f3f1f6c78b53acc367a9e3ee7e2c4f777a8cbd9057ba2ebf,
  0x3d86295da3dd013acc36795782d34acafaaa94a2c5053ed43391625f50d3d4bd20b3da49814e45ebac7aa1a8aaa63a56d4f99ba4769d6212859ccf7678eb5653,
  0xacc2cfb3ac76bbc5ea0b010bd4cc9e63c5c3be166
      ]) (by decide +kernel))
      (br 76
       (chk 8 3 2 2 4 13 (p512 [
  0x427a3ad6cc99774f0ce54a033f7f8a397c909eb4f122acc062e224954d49b8293d5254f26b053b542fb2161df0ba59764758a3d49140509938cf2ecd1405530d,
  0xa8e9508ff45ce93be1e82cf49ca8284a0a30c85ce50936895224b324e779666d2ee7a18b4d4f4b5112c30b544c153a0c3a6ce5054683bcf644a9463a44f596c0,
  0x4a50b43c2edfe75a4e5fe1e3fdde4b5094852a30d0b276efa7bd454b269d8a32ec674fcbe1eaef4
       ]) (by decide +kernel))
       (chk 9 3 2 1 4 18 (p512 [
  0xd8285247514e635745d4b1f63edde2e67797efa3bceb3f202589973bccf3ad3dfe33c2d4cf299daff3de7612ab914f7d9355d9eeff26b0526a54ab63cb3d42a3,
  0xb69e2b6ff43c90a2a629d33d1df0d29ef58b8ef172254ef39e4c779daa17dab414df64fc750be3a94f4fe662bbec5cc24f776858a02ef424f76790953cd34d51,
  0x829daa17da14769310a5c294b9697f2125b157f8953b4eb848b57a858bd6164cd0921298bb61a3ac4fae4ef2fe323fc4adf477a84629df3b216c9c3c7797233b,
  0xafceb4fc829870f3bc82a72404c69e9739f9deff26a284da8698a61a0b175c9413bc7b98e5dab3930c53b50dad94d43602245723dcb1779d42c4e62989d1b527,
  0xa50539858bf54bfccf21f05808a11224e9522c8ca50bb45ec5dde3dd0f262ff29a185095ec045ebbd8a3dcf542461c5c8a8daff1d280c143be2e75952ed4a882,
  0x346a7a1a284d2d3a30d4a911554e8aaa0a9d28269cb692504d39990542d754ce1a9511961a6686a0a42cff4169eb9898bb49aa1f1712286962c3ad93345d3b27,
  0x9362eca92025cccd495e877a263a2fac346a94a3a2e698a0c2c90a1aefa588126280a2e8d9ca32162cf2f486c5cb354a744165a8ca629aa524d51926c82a84c,
  0x52bd17a7f99eef0a41374915c77a7f395a887873490a6895485f56d015f98e8d0ae8e8b5469023dcef11ab531ca631cb53da7ca4a028c87346a7aa108799a925,
  0x1
       ]) (by decide +kernel))
      )
     )
     (br 156
      (chk 9 4 2 2 4 16 (p512 [
  0xfcf9bf99ead33901574f94b47d9a6808bb7c98b3d1f257d3b7f9f7311de759f73726f050e934e0a7da8319519591f682889c047f9a650cf7024d4d352a8d3317,
  0xa857a34294b980ae2909013a5a650a243fd47699f67720258cf60a3dc214c77dbb51d20267a4275a8e2e5ee50c148299f378ca8c7f9f233d013fc4aa6e899f23,
  0xef9e8839b8f550880b3c4f5865a8bb30e429da02ff3ec3ec5f5d9ee13ac33edfe57be62631d372be54bfcef3145067e4fb0cd1186caa66cf1497dbb45c9a2a18,
  0x4c77fa0a2253d8097c44d0b809058cd458642ca8c14eb3d482c64ef053c3af3015a84ddde7a9fe95c2c9bc06822f663bfc7b9fecf99ba4989d25c85da0d5134c,
  0xaae4acef55e521fe9f99e6f151f68587da16ed75c643be16575f25a93d4d55d3ecb54b5ff131ea2ecb17f90518e39976bd1364fc744acb458a6280a349b89723,
  0x1eb49326abcac7acdcaf9fe31c9ebfcbbc9
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 17 (p512 [
  0x68eb9ecd4344b541a3b1982a8c2a4c31d6cf1ac9a96a5c9877f338849eab130c9f93799b2e33d339dbfc77c5546113a3b4c8acd44e9d719828c0a325499d7b17,
  0xc90d778cf1865aa3458aa44a9124d4b15ac4c2149752d1b097f90d3d515051989624091a234a94c9deff0ff4351a69a3261973098e92d534eb4247593ed31139,
  0x85a33051eec38e8c72179318e31cc3751868490bc985cc3efe851ee9a9de859cc5fd0b218d67ba5c85a96bb1773f7f9ec9f810689a34a15893309759ee3d4f78,
  0xa323fe26bb12d7fa161ff1d4651342bdc33d5269a170f09b7595f878bb89a5eaf7f141879474f9ee2570f51cef5e97f3ac85c3da71134b6fe5fd1e0a52cbd212,
  0xb7fa52f50777fc066642dd62a5219b8ba96b335a499152b4b0dee2eceb43cf71eec39f87fc3d1319e61a3a972ec69c165a1368cc253f2a44f952d310b34e1a98,
  0x263a82cb5fe4dc2a59ea0d249b88ca6ec3679194dd3f0b7b8a8a330557c5da96ff4250b89867a5d5f2a4f734d0b1fe98d061f570d342c549a62ba17698797b17,
  0xb1fe87a273f2028a9152ec87aa6bea89a63fd0f8293754e174d23213558cde125d8b551e0a5e9094cc69c1425d9e4fcdd47859314dcad976bf23a99aa4afaca5,
  0xf753c5ca2680952ff1fe89b0c545febd277051aba99ff0
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_1 : ClosedState 218 (0x2000000000000000002000000041800080000000000000000000000, 0x10000000003e020002000000000000000000000) :=
  (br 141
   (br 77
    (chk 8 4 2 1 4 18 (p512 [
  0x7b9cbf33d622c4a5aaee71decf56e3a43d03405872519e139acbbd624fa9e39ccf9e89cbad0360e7e3bd1140cc339d461dee72d64239d035f9033ac67cfe0b37,
  0x7e9d80c644f4adc3eee2929e9accf9f90b434284fa68c5593a78565014653da7c553943e66ef21e1d5ce679031ad0b3050133d7a21cbd4f4a333d323d50d40c7,
  0x748092d4eeae42e1ea38c34067ef52b69986ec38bb4069e87c1cab99e80ab62b699a154b8797320a88c067e42e9f0d1ce55d475fa0e67a9e29e83af53f20b3d1,
  0x9fa1f490ce87a8f5b2eea38a0cfd0fa4ab78b0775da2b4f0879fea7d260a90cb425b495c60abaa425ed0c504b53ea5a33ef630cff504eb2d6873d07d42a7281a,
  0x7d2f4
    ]) (by decide +kernel))
    (chk 9 4 2 2 5 20 (p512 [
  0x7a0a509fe51cb65dc5e86a312f3b93e8c82869b2f2c5ea4dcc3414b9a4ecf42d47818992949daa496a5e61bd61e2f50349d0553d0b3d60e17253d9ea1445deb3,
  0xcfc5a9e61aaeadc764a33d472b66797250bbcd31dee72e70322282c666e14b01076c199eff0ff77c55111fe75c1439ceb3f9053fd9e5dcfc9f9ce839017fc247,
  0x4956c82afcad8cf549774f839114149d0eb1ad07829cea0d2482a52a5a1ab98c87f9cf9721a73d6c81a963590acf20680ab6a120286ccdde20677b9c3e97ecf0,
  0x5fe9fa1b0c679692eab4a967ad54accf67e344f54f65e2967acfc80ddcd64fd2f4f49e9a27ad24b91417fa2e45e1a739ea6bb98bf14aa0a0b01a7ab661d472e5,
  0x64a404cf4fc7ba18cf1ea8bbfce7adaec51f165d8f61194f0b65d89d4f4f6ff39eb6314b9010eb70b398ed034f897c2ce79b9174fd0b2ec488e743d3a7b1053d,
  0x99ac3b22e9f9fe6e54c9f3bc1bb464f9de4967e4e56a7ba1bac7f8ff4bd3f27f3d25e73b989ea7effa7885a0683905314fe99107358f6a511782a86022174f28,
  0xd479f9fc1eaffc5a4a739011414f602ff494e7ada7c9793f819cf370d64f8fe5f8765ee8e9985667e97acb473bca0a125f9014f527c59de6b3d8bbaf73f6983,
  0x2c508ee5a96252aa75b1acc38ff406824fe4a9d2f6a98c6118d6414b9272429f5174e9193d54a1c5321157fd6d42870a0d6eee8b97e1ce8e9daae4569e3274f6,
  0x3fc4ff06bde
    ]) (by decide +kernel))
   )
   (br 77
    (br 155
     (chk 7 4 2 2 4 13 (p512 [
  0x34fce7bdab628f0358d33778a3c0e76a30ef99abc85a662a3094ccac95f0b13305a68af1df0b33c859de67cce722a28cb3ce742e4a42d09193278cf674fe86eb,
  0x14d27ec28c19d8ce4fac47c860c2eb2615629da1c546227f8a899f463787c99e3e62e66bf10b42551a69199ca230513347e0640dce13333aaf0
     ]) (by decide +kernel))
     (br 78
      (chk 7 3 2 1 4 12 (p512 [
  0x3a485a9f4c3ad8bd3fcc380d0c39d861bc38a02c3316062c50557ce440e162c4bfaa8f29f9867390943ce93bcf533e523150b1ce5aa02c333e1a21c16ca5f325,
  0x52071f3bc38ab677c347fb1475ab4869fe61c043ad0ba5a061f4bd7794f29e84afcbd207333890380ba487a0673a164f53356e1a7fc1c428e6604a0ca4ff0cec,
  0xb
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 18 (p512 [
  0x3652588ef8ec2c75a07119992b16b2d43d034241f57681cce0e1deb1162a34743a9594256247d099487d8e90947532b515b7399f0f13347e0641a0e80afe4b0d,
  0xe996a0e9215f4b5eca339c82c3eb64444c96a416928fa9f3f099a6a233b20b3d8084fd0388ad4a6a6475b3dde5355716abb1fe77b3c5348356d017fb0c53cef5,
  0x88a8e5223a8a8b1474a39c9d3037fbbc2ec8fc0e7e9e93f4b453cb59fa7a9d93f4ece253d09abba45aa7a2d6529d8b1304eb4249a38d349fa1e40cff42e9aab8,
  0x99afcbb9fa1e4ce16af9098fc0c85bd48f95e4f4bd5fa16f994c9487a7257925474e74460633dea3a4a34f60221e8fa9f0b222266e944616913d4a7a3e75abc,
  0xceb103524eb2be16b50c54896abf7a873a177f5242777f5260675c1485bd633291f240d072663a679111073cc769a1f3033ad07404e79e9594245fd8d7a2f4c5,
  0x7ce99ec0d46ff20a7fa9253d117495b5258a1ff4d5755710f7f9f257d6e561d2eb3e4ffa18ff40ca5a931f3a55a3e453dd3052727cc0e7a162bb1fea3287092b,
  0x9c3e4634fd765fc0480976405d33d27a8f957476073941e6613c832cea9d5c414fa5acfc3189e9fccc999d29fc244f5015d83bc06668fb0c2837b292c599e3e4,
  0x7b010f568d2b406829698652416e929d93c416028f91fa989eb3d5d7629b154ed390bfab9871f19b5da3f3d29a9ca772b81880a9e3d59b9e8e995aed0f9f85d9,
  0x47cf941cf550c44519818c57c8a32bdea1830328cbb2bc4cbe6fe8321f5b142488cf468855e8bd2854d235761f27d2f6
      ]) (by decide +kernel))
     )
    )
    (br 93
     (chk 9 4 2 2 6 18 (p512 [
  0xce0e3165e13e228d5195a4844195b5918658c2480c44629d71d11d41a123e95ae70a31b4af3882a90ad1418718895980a34475fe859ce57cbcac8853ec15330d,
  0x49493a4eb206e73e4d3928f53a51939cb393b81a2e73a0c50e2a8c8ff82d255b0fa8c9cf2551ca4a4a0220ca2759490ff5a9528356c2c5068298a850d1a692d4,
  0xfca498a579a220ca4a1d2134dea17c834147d7490545e7a4252d45d3f106a4a57038f89910e4cbd47aa323d51a4c9f446ab54a29ab145ca5c7d2b4648ba333d5,
  0x83890aa13dd26564fc809ea9947480a2e68a3b0539c828a54390121d0539d3228c7b979f45a946c510ead22e4e6a2979a6265174bdf24758a1d24ca0e5aa19eb,
  0x7463454f202a4a76f547ca4a02609014b521a6d0507292b1a7f2fb9850ce51516a6181b9fc87a0a5e52c9f6754c8eaf73313352e9b17ad90552c3e50330a7eb2,
  0x722e4850745e9b4f29ec3a96ab94181903a4a7ef541882a0cad20256a34aaa76a4a0a4ce3a17c74a0d01a08d1242829f4ad9ca647490ea920220f1d3154d41a8,
  0xf11f4648ecf5070314239e4a4f656f956c1cebda791aa68996888d5763240d179ec0411b013a54a2028d39d054c8d35487aa64e76288d39d7f1ed5a22e998c70,
  0x17
     ]) (by decide +kernel))
     (br 81
      (chk 9 4 2 2 4 22 (p512 [
  0xe7b0508f74d7f9151328526e5f9730521af575899598b98387fc35832ccb91ff334dd470fa419eceb818ff083a59629e8833d9d7031ff1f139819d692bd6533b,
  0x9d370e62859e1585f0bcff7375c0cb18f9a5905599534048c9494056b0510d294fa94c45d64347cca4759d43b9f387739296190539c833ae0652ceb345de55df,
  0xb975c5c4e9335f882d2ca986827a148359c1c8f9a62357e6288fa72855c91f2d90677bfc778b339c834cccf9285ca0cb39c88313cb374833e1a5c8711bb0f3f3,
  0x8a9f28ea1a2443ba64409093a932371722a67e57e1c4fe13297585f8bf7cc2696e7177214c52e4a175a96ef0cf3e4c124a7aa336326f09137494a6a124ac513e,
  0xcbc4561280932509095e499829477c83e97ea8a32829f30919eb50d839952cf3e5474870f372134121a4ca831113294a1a8092960c994051d7c9534a62325272,
  0x1295ac14f942480a1a4350161ca95a8a1414e950cf984cfc8ca025c
      ]) (by decide +kernel))
      (br 89
       (chk 8 3 2 1 6 14 (p512 [
  0xf5ca528690d53e8e40cf933d019b9011a70d2665e2029b9ea0eed3a78f54052fae87761c2c7bad850bd41cc6b3bc1d0f19e5b39e9643c9f2234141c6b2667727,
  0x1c990c350606908b987a7441bbd4b291427390533d060af0343cf6358f50fe3dc0d3739e565f468c142829121c99819eb2909f6893a40e4a4cc36773f27243d4,
  0x1f81cdc819ea7c8bf3e9a240d0f848c329a74c3cd321e4acc34ec7d8190b416727f4e882884d05594b61e21da70b1ad3213a5f90f031a6f51ea92be55234c74a,
  0xce669d2c3fcec3fa178b81ae420dce2770388a0a2c49dc0d3e40c81b0d212570916290951484ff1d206a7c153a4ad0f4cc3456495be6164ec9dbbd5f2fcafcad,
  0x52c85ce4e70f654a970f20a80a3e7390515985a770114ae710eef8787f30647
       ]) (by decide +kernel))
       (br 65
        (chk 4 3 1 1 4 6 0x27d4b22e85c3c7b56c0ee9f85a1e7f (by decide +kernel))
        (br 97
         (chk 7 3 2 2 5 12 (p512 [
  0xd829035ca7c938d621f0b1ad0ea1d2cbdace4dd3e13c2da7dfe2029ba7e4e8ba66265cf5b10d43d2920b0313ab985cac414fa489030d642922439f481ae53a7b,
  0x510fa99244c52e41d90334cfa3598a9d2ce7faf687905818775c9fc6984cba4fa6285ac064226e7
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 18 (p512 [
  0x387391a7f39aa48298a439a6999494745d0b2562f4e73189cbe4e7d5a167f2166ae5eaf99e5f8cf0c0a535d5469a30c254119f1719f2517e39ecf433f9ce6eeb,
  0x1721d3339aa4968c18ba1292a662d5093d85742da69f10e3a52596a569986905103629721f4b993a744696aa50b94e94ad31de2fcef439533f8cfaf87fa19cc4,
  0x3e4bd3dc953a495030f30f206a52c42e9254e9254f8d35294358c2c69c5c576327489f8bc15721df1142caf4144f5333990349efeab8b533c7b42e9a92a74809,
  0x9f819fe5b9dcdc3be3aae89f18a509ecbfa1a5614a7cc067a1fc9127c5e9ee4a1ac7b27d1720684a034d13e698f72f13e778bd3dd0c5554b2a53327ca0c0ce6,
  0x7c95174e8b9528a54cca464d397cd4c415629084ec0c734891b0d3fcac3ea66a69ce3a44f54d675652f2be163d4a795e5fa7e8b9ce7f958e95648f962734bd3e,
  0x53e653251fe51c7f9ea5356c748ff29ab7670ad4e93e4f284fe142929725356d0e1ce86a23014a45aa3e47e72ff11fa0a52f540cf73b0a17ca0a3a4578ad2e48,
  0x9d7b4cea62b5152a71f20b3d9489f244a9d3c88d743e905a5cb435abb3d1fe2dcce1b5b1394fcd61f4ad3d8b13a5012b2e745c40cff1d5c90140e1a42d8b15af,
  0x9e87a2a8f85b9992f41c83c8501a090141c4056a41d1da09ec404f55aa827f1016895a7aa7e721eca5d9d079e89112223eff40682a79f443ccd720dc7b0d63dc,
  0x3e91156c343fcf556ca45e95257941404829f5034e83d8ed4a10e7d4254d50ae4739f221cabc7c43bd5fe4755f21c4ec161a9492f1fe81d04d10d6872bd734b2,
  0x11f53cf525e273214760e7ad24c0c042427b1fc7653da3509210d63d97b4956d4c47511
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_2 : ClosedState 218 (0x2000000000000000006000000041800000000000000000000000000, 0x3e020082000000000000000000000) :=
  (br 79
   (chk 9 4 2 1 4 20 (p512 [
  0x1b3c4dd7e3246e2e2f4f726aa33050b146f91173ca1641a65f6c303198abf20c5f8ad76a6cc37d91746c28df6c38c907509a627296a3a80a127cb4c50a6e16c7,
  0x1d85bdc5ac6c466170359ae41ea679ee74b0ab52f4d18593640d0b5c89ba992f40e1a26abd5348120685b3c859ee4fd6b1d3b6360ed8d93a5caf42d6364da164,
  0x5460677b9c699a274ac63a20e1f4bf26566578f4b11a67976c3484a3215abd75886ac49dc75460b14d5f63ee36a317e7dab43ace62f67228e2a7b76851c1d011,
  0xa0ebd284cf19ef71d698beddb1b2062feae42936748cf4dd3145d2d739032d48da06a8b9cfb12f4b6b248c2d6233d09081d659e62b9c73bed3217f033bd2f3a4,
  0xb4f55bb4ac7379a8abc0cef132a10e2519d2284c1428facf18267966519a6b11d23893718a9db4aeebd8e9011ce80a67699f8b5206bd58ceb296e71cf5b8b873,
  0x626c7bd0cc54bc5698aa37dcdc4259e1830b1a25faccfb1cea3216d3588e742c4d99f635dcbaab22c7531e69ebb9ce56d7758e6e7319e738e29d5e903206e710,
  0x58fb9ca7eed0eb26caf3066a16a60cd5ce8ea2242ca35899542df63eccf76a047bac699b36bd869c2e5e0569ba18999667bc2d034e8c530503409461467bc0e7,
  0x1f6bd07369a0659c2ccf17aeb1f675c5c2c4e985a7f1d20e8
   ]) (by decide +kernel))
   (br 76
    (chk 9 5 3 3 4 19 (p512 [
  0x345c9fa6684a5681b9c4dab6f79b9113050118a80b9c838690314f45d0e214a94dc3c4e5294ced33f202cf27ae78d92b1ec8987ae447158e2e73cfc7bcbdf6c3,
  0xb1c23f0b4465263a2e4fe262751307b28e06564f5275ef295a853d0f0b4ac8490263a6c95936f58787f31462a752b26c84a7aaca2687a23297390b12f85ad48,
  0xed1014251d679daa11de792d45aaf5671b23a7c8b183a368b9d2809de42cbd898ef106ed20276abc5997a85a6e1e1e483162a305f9f8debb7d8871f6d3c2d175,
  0x51929314c1534ed7dc345e90d7399e33ce7508a12a4b58e8b17690751d170de2c4bd5a867c2ced50d3c39ccf3b6d33f1da7b5d89aa843063a86b9c58bb54640c,
  0xa84b9c4d90e40b3ced50842d7a62a6c73a8df7370a920f0343c87b44c1599594050910b3160680b9ced5d884a02e72c4314b5739ed07266ed4d90723a77b9ced,
  0xd4eb678a34e98a7184ca42b4953f8f716a6995e7bc2d3b4ad66758bd1de84b4cac9573b5629eb9c4fcb173d0c5ebdd361d69db3c759364263a9db9d463447ca3,
  0xed5e21688d5ced2067cb9c39d7a609e442d5b879768327f430e9889eab55987bc447ca227ac5c7bc4c739dafb5197d5558d2741f2bb33d5a5794662ea4739f23,
  0x57c3ca30d13d8fa4196b394fd6662a743ece7858b5879da152831e4b534e222feaac4456b2af93b467bd4a1a2685bed7609569be4f73d47aad4898f65a98285b,
  0xbd2b2ca8a155c9b1ee0639cbd848bd7daec33d7660a3aa3109759ea7dabc9ebe4549428e9226899eed0a35a97a216ad99e
    ]) (by decide +kernel))
    (br 80
     (chk 7 3 2 2 4 12 (p512 [
  0xb34c76a8c7bba57233c599a621c9b33ab433d5a8ea9aa315a51cbe6e22aef2ed4314d599a6c198e2b47b21d370b26a8aa7ae723a98bb4819ce6990e76c5e36b1,
  0x28c3bc6d372367bbb43ad4610ab31d2bb28e364266e41c74768f9af8856795f9c94d33e063ee2e3ec26a3a76a8c67ba502226a1ab5071f70b63885accb
     ]) (by decide +kernel))
     (br 103
      (chk 8 3 2 1 4 17 (p512 [
  0x60eaa32a41cd6675c3c949822cceb88a02f72a68dc1d7e2cc769dead2030710941d3a56962a3738e72c4ac97f1b968c12cca31465460e9d14674aa49eab6329b,
  0xbc58ad4bf8da545687bc2d3b0bf7bba43fab566212818eb3fcd5431d6ef1d69d95e768ea43c65466188389aac4e61d8775aacceb2069aa868ca8e369d1627598,
  0x321de9bc4488987292c56aa329a162ad166f73acef3d4e91ce5aa22a3948ea4b43a857033bc81abe77a8ca8c1e1a1530d3ddda4ec76bacc34ac619670b9b9291,
  0xaf2b4a9943466369b9037395e41acc8d9d2c315a21b1b77a8615b034066a0513a9868d9114a522a92b57e27a569da9120e
      ]) (by decide +kernel))
      (chk 9 3 2 2 4 17 (p512 [
  0x6ebf4e91339c60a83292be94cde7a26e5af925240e9a17703868c796c445ed51819a62fcf71ef13afc743dd534a6268d9133e4c78aa9a3de222a49b86bb586a3,
  0xecc11829b15ab97d87f3ecaf3bc4185f5693aed296549a6f98b84d9dd6a17e17f3f7dca44ea2a89a1a2fd033d5023ecf55891340cc19ac5c809820952058994a,
  0xbf0c78a90a7b0f6a993343c5fb1d7b071665490f83c6c5e9a23bceb7d9a63cab5da9b1f26155934c9d13a7550c3be062edf32926e83a073b73877ab50708741a,
  0x6bec31031d5860eab51e616b18e8b12fc589432f5ce3cab4c31a65f9ce6194110a5693542cd329996fe3de873706d4747958a041ed7a56a745f9a6c77c8f72f4,
  0x68790218329434811ee0642c5ecdcc77bb0e220e29eab44a622c30fb5d97a8aac4408bf8d96286a23077382fdcf1b20460cdc85b1c749022fc408def73a57a20,
  0x518283619591ecac9eac11eb074245e8376095b0f588af17a7b976b130df64a4aca12872ec3e95a5494342ce62b58e3a5190f6bf31d0217e7ba8e62a1e6ebd26,
  0x39011a67b3eca95786b0d38597e7c9ce31ced2f50b216e74ee0e17a94c2e361a70f74accaf3ed6212ab12053117eb361a7457937c0a123a5074dd061814257ab,
  0x654b5f20878dc5c434568d90b0b1d23a50d589523dca47dbe4a6bb41ee9aa192b6547b9db295998a21ce9548f98bc45869520e749060f27b939a9a37073a5666,
  0x34d3574b0c818875a9f6206d35990b1527bafc8395afb10a5d9f6837685a93f0d5073051f3faec699de37a5ab3087859de5fa0dce0bb73b04d35792913776a7a,
  0x15a731ec830b954cf61ad5d444a9698812b5077dabc3ca329ba3657acc5790b1e4bf3e485bb45f8aee72a5664186d7dac4859ee34e367d9f20fb11
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_3 : ClosedState 218 (0x2000000000000000002000000041800000000000000000000000000, 0x400000003e020082000000000000000000000) :=
  (br 136
   (br 155
    (chk 9 3 2 2 4 17 (p512 [
  0xe9870382a6c4e5153bdce29b51314ef7b861be50d19e31d86f721a67bbc8490d53d09c5c0d36605012fa61c0ca19de3be3af741636236f740c3a6a2aac1676a3,
  0x68ef46458d523dd4b931526297a751865896a5fb04609623de026288ed652186a6485a127bab48199e7bcee3646c59e9af73e53f23680b9e8614d1b5653b21a5,
  0x39a7d7a1cebf18695232f754833bdd215291d2aeb317e4fc0caca3b0b3bd8240c8d3dc4aaae7bc0444b1481a030d4c86742c1947333ac477d652116a81a16f75,
  0x16b0559815d1d59bdd7f1b0bf2158655d4f4fcef1df0b1413e5673b4390b18634d023999d2e2124ca76588aeb3212c321a6190269d5d3e13f574ed070307521c,
  0xcaf638b13dc3058659d5c7bd0c7b9a72f2ae97b1d3f0b0fe42c8eac6979787cc2ce7abcac69a267bcec485da808639da1e4b57ba7d3f45ce7618ef40484ad4f7,
  0x30cd34bc4f92f598e6f745cef07325ed329f27598c3186d349ccf4b83dc974c97a52acd5e2be6630c599872f3b
    ]) (by decide +kernel))
    (br 141
     (chk 8 2 1 1 4 16 (p512 [
  0x4a12b51ee23ae95e9de76a353e738eb3dc574757e2154f3bcbb25ab2a7c5ea9ac547663431522f53e5d9055953b4d85fa0abd808bd27ea9a9f2f3dc86a8ddf19,
  0x3d3e314a6c3d4f17a679daef4d8b555454eff939c8ef202bd3b4d39dcc482884bacf74d9761870f33d3f29aa9a7eb32ee022d5de3b4c342480c15463a4938b15,
  0x80d3e9a406663bc589db559dc34b99ce18aa934c628bd2b5534153cef438ef0957797e7531546424bf34c77c3c6896aa9598d317e469d59317e68b27411dec9d,
  0xc5b0cc5af4a69594bc93ba57b4112d5aa0a46a945368e9c9152ec752950fa0d6c81a1e5350b5d8bd2174d4b485bbd363bd474f18a33d0596a3a3bd1d9f9013bc,
  0x16b2d272
     ]) (by decide +kernel))
     (br 79
      (chk 7 4 2 2 3 14 (p512 [
  0xe618a94d861c2e5e81890a322d60680bae7e101b3a3eeba68c341d031370156e6628ce73b473d6d4f98c345ea0e1869534e16c712241c9b45cabc0d9e7798f3b,
  0x779d280bac42e3e77a02d330c829ce6098a61a6c5f9055899
      ]) (by decide +kernel))
      (br 134
       (chk 8 4 2 1 4 16 (p512 [
  0xc99e8330efe40ced20e5ae551f2452a4be023b6b73318a53cef49d6a53cef58a2e40c304a358ad51728eb29632d679077692744c51c0ced61828e06cf30e6731,
  0xcf0119eef4dcfcaea9a41d034a5212a22d59f1d45c76a4477a0f5958876ac4cf1033bd9f1d4ccec5192d48496ab2bb25aa33aace4058639d2b9fcbcb38af1224,
  0x2a5f946809de8b8aaacea3151465468eaed2b678b53bcaaa56b3a42e707fabb3c608a93157663a8d322fd2b44c95a9e51c0cef5884aca34ac0d861511d52b031,
  0x2bcc73ad0312273a062659f291a24c877accbb2ceeb73cb4839de9392973a169692d45ced40cbf489038eac485a06949dac31
       ]) (by decide +kernel))
       (chk 9 3 2 2 5 17 (p512 [
  0x69869b0f943ced8e2b62a50941626d1314898977bba42b44abae133140e5233d03404c777860b9cc320282a26bb11d3b54ac71ce82a2661ca44fdde89b3e32a3,
  0x3b6465263a0c2f5297bbbe3243c7c986a52ecbd2b443e0630dee575de2fdda30ccf3b50999ca6629b1ee83a261868d534a58088eb0dd244c4aa268d404c51077,
  0x1edde3e4bd80a958e1825e9ecbb39cc313f4e5a21a2f77490942e572915576906c718e7bb14ac8e963b06829ef01a1849555394ec5f8bd639ef011525794f50d,
  0x299de1d681af4bb30dd22bd8a30d59414c52fcbb8087b55c4fe9ae90f6abab45a95e235326094f748f73a55b1f31652256d14b48095a3190e5daf4abb0c569ee,
  0xd5a49c7b17a1864347d6a2f4cf57a5c6797a30d133bcbd3d9d2a52a43be067bab632464ef62957176699df4d11b3b1622ccb14a90356c242c5d6f798ca447cf6,
  0xf4c8ef2af472e73b2769cc7cbe9de9dd0eaa42c4aaec419a29729ebf1ee96a0aaaad4678a1cb5625a82d5eacc61976235021557aa574889a1e69c24f716677c0,
  0x629522680889ab51a44cb382a6576224971865988966577134ac59bbc82907405055d96695528599ec1a35743c4cef9db1c5799350d398f9de18e58c4c7ba0b1,
  0xbf41aec5f8c52fcc34b9062248d26576a914a4a93241c99c28bbaa85daf58a1ded320abb8cabc629ee2be022c5de202b34a885acd133be560d189ac4ad10742d,
  0x1a6d15894a970674392e528f995b0c544f93d96230c763197e254859a6a52d50e14b013f85ac7cb112e
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 161
    (br 141
     (chk 9 5 3 3 5 20 (p512 [
  0xf87f589072e51576a853e33cb912a949eb0ba7a7e16a3460b075f95b2549fb1c3b2e45fb0e509cca7aaf4b0c32d63a80942a98782e5da58a844de1687ad5deb3,
  0xfc4fcdcc74dafc3b50b618749da45d463b5370712ae767851b9d7e39cf61865ebee7ebb1a226c7720eed508ad28c9bcd43bd2d6a49d1542483a967b90993ad43,
  0x455fe80aa67ea319e82a5ab48f73d83dc56259cd866391722aa598e84ca4ad87f3dd863fd9f351ce849ff1d23b0551861e0461aa45489c7d8fb399869f0fe67c,
  0x51a9db04a9152a5ad441ceb46ab4b122a5483b3acfea10b130ea69b678aca0e8cbed09182ff30ccf7387f33d010c3404fe2859f3919f4b105285fe7dc542931d,
  0xeff13e7fd3cf77d8cf2025aa12eb3ee7e9b147769869b8f71f698bb45aac6fe7797f45c26eee4557154ca9ab9fc26eaef77f861972509fca3c554ba78ff2964d,
  0xf0e95e98aeb568a1548f727cc318630d077fce4eb2160fa7718dee4492aa95a9094551d13e67baca9b0c7f93ef51fea799f0718683cc5621da8285f4715d072e,
  0x283de969aba485548258ee7f17c73105466fa3aaf4f2254f712ac111a4cba56ac32aa319ce3fd4f2963ba328a90b1dccf46b0ce72f54a19f7d19ea112ae71eb0,
  0x1829fc150b1daa121684b9c93ad442962404f53ec5f2a78f202cfa39cc4fdd27b86090a7f5
     ]) (by decide +kernel))
     (br 93
      (chk 8 3 2 2 3 14 (p512 [
  0x960a12808eb2f65e29b0530dd27d87db0c7b39c769d68ba027d9cf535c91920a8cbecad39c73c245e98373c5ce994cfc849da3e6267d8ad4be1628d1341e2ec7,
  0xb4b07757216f59c875a3f0553dd32918674962568a5838e729ef922698c24f51f27db0489ba6521f276c4c39d5a74c24409721fdd70510673c5ea7271f2ab8f,
  0x12f33d3968cfb64d8727273a0274a3f572768b8fb5890539c3b45d8620a957692f39caf97f572bea6b913d315f27d8ed2e445dce67a167ad2cfb5691f64c85a
      ]) (by decide +kernel))
      (br 77
       (chk 8 4 2 2 4 18 (p512 [
  0x7858ed7dc1c67a2a7da0a7f9294653111f808b18ea324660b391d6619ff3f1d7212171520a75a7efb6095112a5198a6391f9fc25211ee90c64859f675c555b37,
  0xc4ff27e7b98e8ca8df73910f7c98e7a9ee43cc74648cc843d92eb121ee91fe7aab63d4e2f70ff47d8e6099e95858b17584abdceb7dab4958ed6382552163d2cf,
  0xb7f8eb42d21217191d71594851bfd8ee91012553f758acc2d8e42c85ba4a31d715949ce31c589471d1469f9ee95c149fa024fc545e96a5891d74c2dfe414f92,
  0x33e9652eb65554643e62958a5c3ccf3dcbd859f6ff2b6aa921858fb5fe323fcfb8aca41f59e3d9095e921405694253f30d0233d3f27e84aaea33dc30cbd849ef,
  0x12aeb1cca31667da168eb1c2d8a0c7cf5
       ]) (by decide +kernel))
       (chk 9 4 2 2 4 18 (p512 [
  0x315a6298397097afa274b55cf77f87320a8c9ea90a044d54d80a2a82cdc77a2a829db296791f2cf372752920e899477589f3dd5c9bacef71eeff226abb1e76a3,
  0x3e5898aeb16c9bbec5fa12629157d98f3f0f62131f45d3f94d2df217eeb30c52a0e9c94b61884bad4b5887b9fdf6b91d2689f2768f754d87291ee75cde0a4251,
  0x1531d531f6899ee949133dcfb979159c8c5d2cfb839ec44dee84b0dda52c94ab44e6829ac04a5c1c3fb0efb23e4d6027dcfdce21263d2e2e31c83a26f72265f9,
  0xd2e216975e885a5d623450b4cb06529b89792e529430b0a53d986f9106ed638a5c1cf7304619dac713a8587b31cb987d4c859cf29958e743cc131e76b30eb3ed,
  0xdabe29eff42d825ba5cbd3e3dd7ec30fe7787abde1649cf747415f0b15cf762e97071ee2d4573de96adba5723e425e970b12f151a25e933090b525e162dba442,
  0x533c7da16f71ef3f1f7270b931eb63debe4242f3deef4b978f71063b9cc484f72dd2c4290b7b87fbdd0ba58c7938ac908f71ef0ba5ba4414a8a430b7ba4e197a,
  0x3b20abf39d4d3eeb0b61cf3f3ddf64fc5347d5b08cc7c9e179ee961fe67d2e562c463877674ae1649cad9ee23eff2e4f663d2c4e5213dcee1dc2c39cadd25ccf,
  0x3a66e948bf41b3d2e3045893a17d4c4893329102465059497283578b1414e7304ed212779ee42dd260e2c7ba163b46e2c4e93b4661fcc6102b52f41fccf1f9ce,
  0x1729f31c5742cf71ee3b4f942ce73fce7071d2548e91d2568ad
       ]) (by decide +kernel))
      )
     )
    )
    (br 141
     (br 89
      (chk 9 3 2 2 4 18 (p512 [
  0xd5a8bd698ef34dda3a50112f4a4ea87c2c4e65e9f9092c53f274d60a4144ac1ced216ef3d4a6c05423b48ea1676ad44e6167bc1481cec4261680a0a76a866e99,
  0xfc80a630f2e522082e92247140490a82848cc748a51e50a489d477a170f4e876a7460a7c82ac477c75419daf45052d859591df212963a9770b3043da826097b1,
  0x21542699f482cb4465724ac1dda9f0fa1c47d1de8ca14894fc1a8fa75249723bc81a027ba16679246996b0f1d2699d469a0e8cafd36144a4a6f2114b87ae54a2,
  0x26a58c1436a5258a551d60b0c778a5475a226f0541e124756a21a98c0cf541c859ee7ab4469d05620733f93a3a4f7304ea214bf0521a5f96b1d6190b4250528c,
  0x61e1629aa4e69b44b53b480a929bc660aa512967a0a21a98976d324298a85da55d6a42d0584a548188ec2e0a4156a5650b07f8191d415eebf23a3a60a879e50a,
  0x7a8da23bd07a0907276828b67b843a8505339239b4b486aa5dab11213d6166996a768749eb0b8a881b3ced838b5808cf1da85a847934e322e48599e2dd2c69aa,
  0xb50510e54237bb40714dc74ed215425a8b50fa84c7486a32ed518b5344ed28f3f4e9d449d0542e06839ea0543da746
      ]) (by decide +kernel))
      (br 93
       (chk 9 5 3 3 4 17 (p512 [
  0x898e3fd053a477490675883eb3c8d3a95b40842dfe6d10d3533d327111967c0542304cf1fee70b173a9e82c0cc75f8ff5fce723a7397a80b145f99f194d67e9b,
  0xe733c7fd5ea629eff638cefa3fccf14f41dfe8299e2149b491fe39d9e31e2a18eff33d127129e20eff6998a51a54ea29e3198e9abfccf9d8e733c28d1a3a8a35,
  0x33d4f11dce164f5015549ecd50b828839f6952e5da10c7719f1931546a1119679537f8b9ddc21a6b5718ec518a9488d4a6168ed3c4ce0e73a9ecf2b612a1dd3c,
  0x9ea3b69f7d1da3051a758c91756d8aa310320731bf90345d492068bdfec6a59033169e31c62bfce7b9cec9698a31458afd3f7390141d9e4fccf4b4c59a867a9e,
  0xf4fcbe3acd54a2e4e91da8397e74d04712c420f0b3d4a558a54234eac998b310be7d91a5fc05527f27e25f5b2e5497d8ea23a469da75988bfbfdea30ccf212a4,
  0xa628fb2e645ceda79356783b4d4c524df462a6a30d359f99e5f1a65a9d42fc053241c256fb4f0a78f77db9c2c1999e2fc9c4a9f6749ea989d47a8f593a033f0c,
  0xbeb65ce16152ad9a8e71865f62a64839d27a953ad9172a4754c4f59a9078585f808679db4f3d476cc632a510a748849c4f59385adce161637d17ccf16276c2d5,
  0x15a58d25010853a56261833d6a73dce1662a54549624
       ]) (by decide +kernel))
       (br 77
        (br 155
         (chk 7 3 1 1 3 12 (p512 [
  0xe2c54256d4f14f77a029f859154050951986cf0b5868bd3054f55ca38c8cf9ac143bdce999094cc73a8cc367cfca7a666191d4169a47481cd505519352c582bf,
  0x51c6b63c5aa1aef56c54901436b24d5ef0b10a60863bbe1a8aa12a7c7490a76508a14ed5a4e5094cbb47b9c
         ]) (by decide +kernel))
         (chk 9 3 2 2 5 21 (p512 [
  0xd0ba4bd45268276a9f072930d0e95e9a267bbe3a17a748f54760e44bfc9ab3c38b9c28d62a6c366219f1d3b54219e85af47796aed22a75ca45e96a74a9632a9,
  0x9c77946ed27ecf9d95b216698d342f02851eb4b87ab45885aa945ea260294880cb529859ce678fb768291946198a58a8ced3a424ab62a0f524565a4ac4ed8683,
  0x7a5891552e5a53c6390a49162a12d6163bd07435194c483a3262a1b7d16aa17387d3aca1768eb0e69c8922c5cf7d0fe8491a235828ca859e3d4b12f51523286b,
  0x19ea7852eaea3d254f29c1e16182f50ff43ddeadcf49fbee6a30d59107acd2c8e92b034b467c0539988406fac32d42d602a491274af4ed8ca948a9822137d235,
  0xe42934bda48f52c52a2963ed0360962ff3b4cf31c2d60274af4296b4d25015545e963157f9ce1f77d43e7b3f7785ea674f28251e724297a81c049695751e92f5,
  0x93bd3119e77a8c98b0eb61830352d5b3bdea2fc993a4679d6ef4a9053a4c328c679d6ef8688792d2748d7ad249697a33c1c99c3616b10f5839213a4b141cc720,
  0x108d7fa3a3fcf7199030eeb5454ea3fcef26251e32bf73843a34952624fe32bf678c376a8c4c5a67d9a22d4c3284ff34494a673121f35a48bd19f593adde21ee,
  0x71838c140532554e71fe9fa7a7a9de993a4a386e3a96ca39cd0f13e819295e9def7a593f41c9f9054754924df4699cf3b9c9414c5dab523a1cc8d5f9da67982a,
  0xff42c330998095b83b1469a6b3d29eef0891f51a5fba41c50a609223ac643a5fea7cc4266d346cec85a0a608714057a738
         ]) (by decide +kernel))
        )
        (br 81
         (chk 9 3 2 1 4 17 (p512 [
  0x39da7794a94d3d9e0a65a952569da2d50ecf50543190a934d726098e2929bcd468a6b19679494dd052e47fb4ca9588a0c64a9262ff3adce2a4b1162b931ddb3b,
  0xb54258aa41ecfe7b851ec6fb56e2e5a4b2a655b8eb141a95a9f6b931c4c5eec30ea82afaa57692930cbf1da4cd864694a609d5ce3b4829da56c245f1de9bcc48,
  0xa33cb976a84359a20ea69a94e75c9593b4d36187d91ac32fc3fd867695a5fb4cef428871ac7396a67bbe9611a96b0c4c9733d6071d3b4525f7159a82d63acf3,
  0x45e62425051f677c54619cf039bcd45554d3d5622d4b98e84c5fe83ab6b16989ea9273bfcf716a84c0c73bee6a33cc72d52d16ad30b531d6260cd5324dd3d33e,
  0x4345f686df4f714b989d5daef0fb40d6a698d3749ea4157e11256bbc3fdea9ed24235124f4fb39d5a4bd7f56d7f55be8bf3bcfb3a8ff0fb424ed2e5124bd7e75,
  0x4738577fd2c405fe769cf1527e97a6641d01bea6eadce43a9824698e5aa665f475588406968ead4852c59e2d50d2c4ad16a86962568ccb99823291275738fb2d,
  0x17d62d2f4dd5b1125f9d
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 16 (p512 [
  0x8298c745fa355207e4694d5b0ec3a9dd4a8514f80a1a7a8fb40c529eed14f64e234b59a844df632c1092698f2554198be9f9f6955a8679f4b51c4d354a65869f,
  0x2dccd4f5690b3fc7f314bf0eabd39d6da68185294f29e2b3a8bf0b1eeff0ee58ce67f8ec4a9725f8be1d4fe0ed0e1ff7d1d4e35b2820d4c53a88aaf45f1f6ed2,
  0x4fef6a58829ea80c2cffbf8e755e6e7785694262c2cef4fe9e3b4b139d4b3bcc5d3ce65318e629a2998bd17a63cccc62fcf60f6ef3d53242dd23bd313d50d152,
  0x9de3b858359425fdcc5fecab4cbd7727a99c5c5fccf938f55483ac9df74739919404bf5ed4b09f4f3d45fa9e73af6a59ccc5a9e524738c8a1989ea8090b9be8c,
  0x4869da8a9ea46aa443ca79ea5b1ed622a5da95429821cc809eb3940c2f8fe879ec80a1aa9092878f6b14cb0c5893d9aa128c9354650d738bd2e5da68c39d55bf,
  0x2149d20e45d098297ab11355893f1dd0d7387767bac858bea1b0b45d3f54858ae
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 151
      (br 125
       (chk 7 3 1 1 4 13 (p512 [
  0x57b97b3de6ea30c69f8a361955588809358292b849533f7f8ff20a89902991322f67e61a5ea62a51910958ccd2786aec5c8c1a570d2e57627c99c35463ae6eaf,
  0x21c3060a2b5729f4dc42dee938971cd774fc854f885bdc9fc9d32c3105ba98a4c9051530da38e73fd094343bd7260ac4f99990560c4fcd77d7590
       ]) (by decide +kernel))
       (br 93
        (chk 9 5 3 3 5 15 (p512 [
  0xb28c76a9e99c1d4a0ad7f8b12b69280a5d7a42d651fe25ca1a49c43b50b41d1a50a545296650c05323fc8290584ac456af4a50c564c1b30d0e0ad4693a6626c7,
  0x2c829cf074b8ad2550154890bb5052c4c5518ed485591ce7530c8eb14aca570b2b280aa53217f09162cd952ff406630d10725682cd55f49ca68b383c2d622670,
  0x23602a920ae905f35a8c38a925ee0e1ae029fa5c25ec6b3a7f3d0de4fd2e654ed21d47130cf2b7fa6496ab2568c12b55e42c76ac5663b50118aff39c5760a76c,
  0x96282a8474a0289cfd2e5ec588892fd3d47e6a2fd526b10f13315464c485a95212c54d11a1da7d4baf45897a3ea2aa6c255aff1054062673a1247d0142d930b5,
  0xa6644dd30110584a0e73a021d31339d861c4a32b51930dda3b4c31da61c250139ea6b920a26707216e9529073e471455524acb11cebd8c7071625292b85ba469,
  0x424439f284c4ce729a9e
        ]) (by decide +kernel))
        (br 81
         (chk 7 2 1 1 4 13 (p512 [
  0xd6133775b3c869472e6ae6393d1f24c5352328184cdc82ae4439ce67a75d71320a84a264157239e1a414e79b95713c7754cf731cf629e5f9ac1de027fb9e96c3,
  0x90f7073dc58a1a46a6e1eceb439074250d4cb9c99a02848d3638e72beeb9bbe427dd6839097c8d33ad63050c52fcd6ff2ae7ba9627b1920a9d1ee4655f2cec5c,
  0xb113e3dacc465730
         ]) (by decide +kernel))
         (chk 9 5 2 2 4 17 (p512 [
  0x698241ccf86a7d661823eaf44aa7c7b13e839ced3398d13d4eb1d71317a75a04598b34aa5689a02c709f194f731ef6b1884c2d13699d7370a976a0282c3532af,
  0x6453e0a45476c1d6261a9441e163b4a55690744eaa8085b98be58eb310b305724e89f17a5250d235db093d4639eb07415a618e569ec4e8e256af4c133ca98f95,
  0x50cf3064e56cc14ad0b3bd2e998684cc2cef3e5634ac82a5685bde6e2fd0728e769ef053063b60e60c2c7490b4a93ac30f63de161e4e93dd8620a7b25d0b76a,
  0x4f8ef3dcd320287a27051ee84c744046782b04939272969734e162a50b95c1d7241d0f34c33d3e619831d1ea768f5549deb11a625d630b085a5d0f61a0e589db,
  0xe21c9f638c73de6e49cc786c2c18a3ed6cea8790f44ce7439ed3242c639398f90f85bfced2164fd0f7fa6ef595b0c73869a3e6f359861cc6756cf662d5556cef,
  0xd858859a69fa5cc78995907bad94f3d61629693d6d0b5a95958a5c49cff8294b42e6a5e89b9eb0bac8689eb0b1ae5a9f608d11e480a1d2734c7b81b07d4f9cd2,
  0x2d051dabf095399d282a7cc15c95721633c67a64bf3a43c8df0939a5e6eeb0f72b7352a435a7dfe09eb3a6f4d1630d09e3ba1c7f8a94069a86a7c5ca4e7ba6eb,
  0x7c9de76a2682d541ac7b5ecf4f54c8a7a1285c15d2970f67a9de132ff1fe5e9327ac2d5a42dd29f18227ce99ea26266560ad34ce94b9cc7b2321ee1280a7d3a4,
  0x18ce910a484f5415a21f2b184863bfcf5a08ed3fca5a563da0e85af55f5690525685b1c3a952ff257370a1
         ]) (by decide +kernel))
        )
       )
      )
      (br 156
       (br 99
        (chk 8 4 2 1 4 16 (p512 [
  0x6142bb4ccc2d2d5b12d5ed5b7fa27539890b9bc744c5fe2344abec7b16cd34d8829f27fc1d06255553a4996188ba0a8c98b414ff4192e9b93b62bec56b4d469f,
  0xde2e1ee8d34c4d9ee99bfca58bb899ef1f61a8c4188d3ddda4d90a162ed3fe82242899662c65b496082f91a50bfc89c15d23dcf91da74bfd051857f9f27bb0d4,
  0x2554a5ebfc5e8c6af4d8a0af43de5af94663f071138f9157691982876c7cf70f757becef3d9854b482a0e30521a4a2680a9450a02991f7317f898ae676c7d194,
  0xf915e256ff528f97d87f9f23d9629721c3dae58630cb1418b11f258d5d66c10c32c5fe8bba42a2858f6ff3f8bb20c76d7cfb4b8adb4d9f5787f1daaf59841501,
  0x162ef3ec49e168abb5171571771345e4244d1f22757296779f67b8abfc85a261ed5722658c7eaa45e62
        ]) (by decide +kernel))
        (br 155
         (chk 8 3 2 2 5 14 (p512 [
  0x239c8fa33011ce67987151826199e3046330ccfc5bfd364cc455624daa2e7136f93147bb0df63e49e9eb1533d1dad89b1361628d608fb61d4461c64abd6e0aa3,
  0x5956a6e1626c3290b4da5267972c119ee975874b4c4f8cec31d2739eeb3ad865564eb2e458d594db0469ba481a26acace57570a5809ea295f23e5037388fb9e8,
  0x665ecfb42ce96184dbecf53fc54d370b216b3216f907ac2df28c8ff20c732cd42c129dfc30cd37f9ce2bc2e53e27d82c319e49d59569724c8b960acc28486629,
  0xe72e4b11194da1657af47590520aeb3ed0b4db04e91f6859d2c31ce5c9621f29b2bd0b5e8f92850b2c51924e8ca2685abd827497b2a70b3a5
         ]) (by decide +kernel))
         (br 148
          (chk 7 3 2 1 3 13 (p512 [
  0xaaaa2e2f54d21715416568fba49085296a3fe834d4b5d215b1f51bd454cfb45cc5908af7691726c67972ef1f27ab4c58c14c55192120ab9345821ff0545dd33d,
  0xa34847da263ed138a85dbfdf26a63e3edda30cfb1337798b151f70318b1f415822be62c54ae9f7134154755185c38c3ad96
          ]) (by decide +kernel))
          (br 127
           (chk 9 5 3 2 5 19 (p512 [
  0xbcfcafccdf64f46b2e31f27a4151d15b355aababb1214156b3b09eb3e969da3f1732e56a7afb89889a02a539c8eac447576ed277170bb2899e8babec33ee62a3,
  0x96835d8838ed4ce9257e3e10f6747e96bb1eab3a7a4a9ded308f8ee9240d054a98b47e02c34d85cc04f515726cc69fa2ebb40e7645c6ae929e8afe5d854f60a8,
  0xd13ed3612e81a0a60d5d8617b21255a69f1578f8a52c4e725d055c8c3608c3678e714c8facf033bcb662c833d88fa5d052028d1ea80cd440692a920e8f90747e,
  0xd497acb43063f150ee30549908bb1fd3f4cdd2699ef0117b56cd24765a29602267072b55331ab8c12c52b2b63a67ab5574ed17628582993ee0a9b07d2067bc2c,
  0x45dea63b97685ccc34d7685983413ee0e2a410ebba5a167bcb4609ef010bd1a6afaecbd9fe0e7bc846096268c75321d31f41cb11414cc5e9ce4c9f60f2123e47,
  0x44d1abafe3da5dd2c32a654c609d303206d318685bdc8aa168096a418b52b4ed5e9ce5fcef3a4c1589310fd87933390b21658b04fb30cd33d8bb2024ab4c5dbb,
  0x6838ba474c04aaa9295cb66a2c48a9da7aab4898c7074690354ca9cae16345411df214c52d3d45d8bba097b076993f7da5c7a8f54acbead52e58882a54216f55,
  0xa6a82a5c5e0e20e829eaa515a956095134c5a9631356cf68711a3faae14a58a147b04fb38fe2362e99a8a1683089528b52c444d4a58a0d422949582ba4aea827,
  0x1f51a44b04319124853d4b4f5568896086b18cfa9923e3d85a9ed62294852c5324148567a549fa16818631dab539eae3ecd3105c09ea3ea6431a94278c68d2c6,
  0xa12c48d1c4769ec4f5125491a1ee26ad082a82a1
           ]) (by decide +kernel))
           (chk 9 4 2 1 5 17 (p512 [
  0x62ecfb27a5dc1c4f9f661aa6a315eaf93e85c744d54715768af93ec32d4598d33f8bd1627157876acd3f070d3619da4051545e6aa3232aa8aba561db3b060ab9,
  0x9859a7c999a68396674af54d1d2569152b52d4397ab1858aea5a9aa94b113ebd8b8aba2f013dd1d13e12ea57b94d45e02c106b52e06899eea31ce2146f60bed8,
  0x9556c7a9f28ca2ead1ee69ba4c3958c52b5f620eabd2c3e4f6a345c3db0cfb89a7452e3a40d0147c28df680a0e41e3f3b52907589335e8bd568819f6872f507a,
  0xb3d3639c359a2b5314c321ccf2be579de7399e9b51885bb4993d4f95685897b0b45c5ea2f057490120273d4433d6273a8442d5ef90ed839d305ad95757c33d62,
  0x67af9179abafe20a579de7b2cf575194b8387b7dc4c4ad9e30df230df6f510b3459e58a0a304bd8b889a34d361ba4a58af33cf746467d2d668181ed7a73abc99,
  0x15ed30af5ea6ccf2b641519242e7474b119b04698eb23a838c91d778bb30ccf8091dada8c574ed566aa41cc147
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 131
        (br 77
         (chk 9 5 3 3 5 18 (p512 [
  0x93fd9e0775dc34ff8585297aff214869fefb33c57c2d034eccc3a4f72bc9d5e8485057fa1604bc85fead1dd243c92f011da955285f92a850fb2868299c2d3ec7,
  0x9f2d1625ec248ea9a264ad536421de5b416984f19e33f0ea797b18e43571526297ed33ed46ff27a187a9af62957b1dd52d32b6bb27dfe1febb2f51954dda2351,
  0x768fa54a544ed2d5d9c419f5142d7633d82834cc34a9818aa8b268733ece4f25c29f6727c84c392f0918aa8af6318589cf414c57b18e43575d9f652c5ecc459e,
  0x42482cb51a425da2b4d3414bf3050b1dacf0ed58a168299e8d4a876a0abb3050b16285b3c87a0696a350653ce73b509ad8c542ccf414ed4f8bb3050b1595899e,
  0x1d22d5093ed553b4f685af4570e2e729a414e79ea62871214c57aa5212a7a16cf1f67c9da52e16ad9212027cd04ed3ee7a68d5b95a04848e742c81bed0958903,
  0xbf
         ]) (by decide +kernel))
         (br 125
          (chk 8 3 2 2 5 14 (p512 [
  0x11f30327caf1764253386a068d3dea24cc76c34b95482c5764bd458e31d8a13363bb632a30bb769cea392d4cd21ad83ebb505a48c52a462ccdfe4648caf6a73d,
  0x38c72f50a2e458b1cf73f90d2e4bd8185eac48554899a16ff1ff5f5d87ba068489d4298e9f18eff4b92d434bd18e2eca93de663e5199d9c4a998e7b57a0c4c54,
  0xff4ac739ff3129f470d293a07411fe3fd31b1a06295728729e7fa5c86abc5898e4cccc9ccf79
          ]) (by decide +kernel))
          (chk 9 4 2 2 4 20 (p512 [
  0xe29b674ac65ece8fa572d4cc8ea7a55d4b42e5a42e66848d14051b513148b91718d0e162bf8b1849ec6b2972d2ed2e21d7ed327c46a96b98fe1ada662a8dff41,
  0x18e71466297e56d7ad320d023dc5460227cbf8ea5a58b9c40cf621685534e959a2ebd1193da162b4a55dbb5722429693ef921652946ed0fa80af447cf685aed8,
  0x1710949c939534d678a3234a9265db0d24e2a45f47d4ab91da5cabc49d1941b1d760a795f0d3fd06bb85ccc739da5f94b5e8f53e50152c956991f51933ad8a38,
  0x50da5cb62e56ca78d325e96bb18a69a8c17aa9315762c6bb69cb5fe2e4a32ec2e5665daa5190af3dc9ddb3d19e359f21cea321c579475b698a329634cc59ea9b,
  0x86f25a5dbb54f27c5dc5d8e4142e6a23b5522f58a80aedff3b24e7a9ce8291361c7b2272b56ea65c89dab6cf2fee70b541676b954e9e40cd34ed2b2ed0d17641,
  0x38e647e9633d52b30e7a5aed5f2b0e94165a81881c645aa1e96cc6fe49eb62a51949c3b64ebb296a3a488ba4e82ac45463a829278c893a1eb340f16a51dabd5c,
  0xc57f92786b1d77311ce848ed0c78496b492af4708d316be1ece7868849da3363a5d760f7c0a974944c3da16c71db0d0f67397a85ae498a1a5caa566474f539c7,
  0xfe3fe1a1ff1376889bb4e729aff3d8a58b13b4afd2cd31dd9c689da6329b172125a9657684b6caa6ac51d56476c64c5519754755229e7fac52f0d0ed3d884a34,
  0x89ebb34d4622ebb418ed5ee165ed2e4f83b563564f64fb454f45d8e23f0b1497f9daa520a909d28bac43daf572122a8c155939e1b4b216598829eab186d1c425,
  0x55ca953c3dc5dbb5a2a7b1c76a9e39ca6bb452ad54fbe8ed42dfeb91765ac345eeae5f88b
          ]) (by decide +kernel))
         )
        )
        (br 116
         (br 81
          (chk 9 4 2 2 4 19 (p512 [
  0xa7a9de7b9490f29b1099a8c354aeca5c4dfe1df0d3dd0530cff4f83e90246a66ff454a79a3055287bc4ceb3d4898a95d88d4dbfc4d59e61c244d9a675c15331d,
  0x7ca52027a87b351364b8b146ca4818c384d05fe4a4911622d4bb8993d4dd3581b0c4ea9509136eb828a12d489ab6c331e2e9926e8ca6a23e9bb0ccf3ac9b4660,
  0x849228d5885345cc13445a935848878bac5061729dc0ceb212cf4f89a9a6204ff4eefe3ecf48aa345c99ea7a069d52c14619762ecb18989aac6125985a92ec32,
  0xa7ea5c4d9e14c84c0d137f8ff3d5039dc5c5ca6a6ad8b52c5d8555baf891404d13fe9257c3ea2ea134430cd1afa5459a759e21494a925ac348b96a9d1732d135,
  0xb4d5fc84a1b7b61880a949a94a811298695a96ac5765053523f2910343586236134d17b8fa6aa7d5e961630d40e7652c295769d962b589bfc8984194260bac84,
  0x4647d4f489a748481062ba34a184a26b13047d758f71f67737151849df0d1ea7bca45890d4f53521
          ]) (by decide +kernel))
          (br 61
           (chk 7 3 2 2 4 11 (p512 [
  0xca45053eb985af4bfa1264e7e9392d23eb94a527898b55fcb116a52a345f13f86a7a644b916a5ce9e9b5125b357f8f713659a645fdfe89a5c4d5fe5ca963ac3,
  0xa7ebb2fe52a3a899134ae124a455295095a8c1326bfaed137f97729a45527bfcd477d1c7aa565252b49e3a94d0616b113d4e9494d551848a51669d3bc9f155a,
  0x4a9de8096ac114b9
           ]) (by decide +kernel))
           (chk 9 3 2 2 4 17 (p512 [
  0xb8875885d906435ec2c1d6664cd3f94b0c85a0a47d024ec535418fa42bb0ad9d5679a8f7afb0c3a97a4393340c7f0b7f8ff20b1f53d3117a67a771994d5efe9b,
  0xc329a56c0e6a1335dc0458c350f097436931d5494b2985dc050347d5b23e54a03414ce16ff0c37fb1eae4251d43d214b44393a3190f4fd195e8ff52c142d4863,
  0x829051075340c42e925358c347b8689870321eeb8293317a86d261643eb72910d4b55b5d86898cc340d41bd95b9d868986818c315dcebe0c6a4c7501109a4a02,
  0x92125d13282a5a668385bfeaebb2aa8e9de8092b4ee0a47ca4d9e16638ff524c7618809deff18ec34a447ea70ba6898ac4bd4143ec7480a3295a042671d7aa02,
  0x620632859fe97c99034141872d82a068eae447cb94a61682a3a8112e4c8974149927f5358c3461b1c44a82a785c94b014c4f54848fa62a4c766a44d0d2fca154,
  0x36169daceae9f041a13337f88c9533f4ccb9242ff4091340c82c65279483fc0d13618b4d3c3fd0733859532848ea2681aa4d342c6193f7fafe34d0b9498e7f18,
  0xde161accf9d895c3ca98676790f33e9669c2d1321a30dee282f7a59a684c746197a4a61f03abacc33cb923ead8b92967b94c3f85b0c859d6d32062f4cf29eb94,
  0xc32124fd9e9d41afc4259e2fda66182fcd7052264dccf47cff26e9499e8f92ca59fe831fe9ba4f1d85b0c8285897acf41baeae12955d9e69baefe9724e54d354,
  0x3dc9b9375fe9e8fc2c4657f34dd69d9861fe
           ]) (by decide +kernel))
          )
         )
         (br 171
          (chk 9 6 3 3 4 21 (p512 [
  0xfa563dd014d967375ec644a885987154851d9baa621c972ed353169225a4098ef918b1522b374a452dfe5caf6bbc763e474c549e6230c28dce4dd7b033d63341,
  0x4ec399cc4ae88d26a9b28e6e869898e93159d3b1ef3752652474a34d446c05ce41467a0b1d404679f47b90b44eba73a0b296199144c7ba9289ca489b1c85c044,
  0x4fa0c32a1a7f962a326c80acd6a33c80af4b14a51d0ff7aa028f95590cd489b5644d79a5a1e95d7c8799f276189b52c4f936eb2068e97294a1a51aec57dfe81a,
  0x1357b9ce85b0eb60863dd033e905aca6cbf2be5620755216c72e50d1f31d598829053e4c5aea4f29132689ea409733521b1d75cdc9085dbfce73163a43e6a948,
  0x89f979a59d63aeaa8daf92d6285ec04f9938f73e65625a9498e86a34b331677132066391d4553e41480aa281b0ca125286a668e9ee19e2b0b4d8f5434f744e76,
  0x93d532544afd263a19495216545297595151ad47594681ccd630d21a4a55325286d44c5d1905436b639d7230e922cd8f2b10156480d265a30d5b32e68aec85a8,
  0x244866a62a8dfef526aa4a5a207491494d9873317b5da672d29a4165a8ed445ee6a998c5a5a8dfe3fd4b2cc82c2d8f1f15a62a0a68ca4908b39f581948818d32,
  0x414e70c65289f2ed3361850aecf74cd0f42d3630d0551bfcad825e6a99bfd8641946599eec710b7fd4c2950f42c2ee6a62d3c4b97e2fe6a2ee7e99d
          ]) (by decide +kernel))
          (chk 8 4 2 1 4 14 (p512 [
  0x11dc9122a969ed0f202949029b1ee29a1e99c2c989372e60294a0a8acd45247b505f698c9efec30f64de7aaaa2a2ec7fdfc4c6ff211ed5a5544fbfcc71ee02bd,
  0x4487c9c41972869491c4954b4b9afa4f933d83fd64954b494a6286a341461a4750d9887f4767b510f52e91b35518b91fe2451a3ca2aa323e879314d5fe7b808d,
  0x925099d363d931a89172666abb52bfc6c5eaa4afe809b1405762ec529d623ebb33dfd9e4dc8aa534931c3dc35630b1f6449727aa4e8590f22a86a34819fe96d,
  0x67c99473d1c52112120677a2b0d27f37519213388a8cf033de52cf22e358ad2028ba8d76298a345caf9014b5054dbec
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
private theorem c0_sub_4 : ClosedState 218 (0x2000000000000000080000020041802000000000000000000000000, 0x200000003e020000000000000000000000000) :=
  (br 152
   (chk 7 3 2 2 4 15 (p512 [
  0x646d3d495fa14e9ebf525739fe05a739fe84a373f519193fd832921a90935478a529d2925269ade2b2429cd7d46252a31b4bd9285da326324c7120286a358317,
  0x2937a089fa8cbbafb9c7e9ea90a321cf19406be3fe9a3061ea5092a36d386a327e8a919c971da49abf3f73a1c87a428095143d017e873c05825863239e4abd23,
  0x3051b2374d1fa518fd48444d467e97c89afa9a0f25ad3636ed10db
   ]) (by decide +kernel))
   (br 146
    (chk 5 3 2 2 4 10 0x28c9aa42bea523f5da738a323ce73dcfc51a262c5135645ca1b278bb044f91e5da4f0b (by decide +kernel))
    (br 61
     (chk 8 4 2 2 4 18 (p512 [
  0x254717a1d4675143609727689719d1346c7ebb4c153c3c546a69f93d525da3450dac9eaf70763993a878671dd263b44045e9743c734784ca4cedb391b4154f27,
  0xffa5a86399a6b7a8c8c94669a5e43510b14b97e5e972438653d53a2641b2e4b1a38993592644d191fad346d4a46c8c93b652d4731fe80a372127e69a3633c242,
  0x5399e9a46d827315b29e7e498cf96b3f46dda2d5fe20aa31fe4790e6b1029369827a373f34cce34d674ace65f0fd4242da5cd39f905224b51da3f67e60d2e320,
  0x68c13c93214393b94729d0e5fcfc53c6c283934797e5184f51c6b43b4c28d9334cb59caba670c613c
     ]) (by decide +kernel))
     (br 96
      (chk 7 3 1 1 3 13 (p512 [
  0x6c66872116a2d493858e224549588711a244c2d174f90d9089121b4958555a6889545192baa6c5d4e414fd5467b27012f169785a2e50c95c2c3394e4cc5d270f,
  0x9886aee2e4fe332d11780a1a14a95aee1653cb0d06333921a5ea8242e52f7099525464acf5539054f913416331b1055e91ba0858aecf71ee9f8590512e7bc2c9,
  0x43692a09178cd2c8c917a090d4667a566533f2164f53f8
      ]) (by decide +kernel))
      (chk 9 5 3 3 4 15 (p512 [
  0x4d048512a9111f1b8788107925e027d29c4ae168d9298bbd44d6027aa243465247a3677079a5a553225ca714e811a69d46c9f12946d176988525d3f8ca8e42a5,
  0xa748a26373f1769ca024e52d8b9ea27e9d3d63245d054e5139489d3b5ee0f7a7ca42ee2f0112a9144dfa0ee7ba8c33a9c33a3e3612b292e44291ea4c6e4e4f49,
  0x25cbb21ed34d4da4350f44c5aa1e69a5512997f89d29c0ce7a879ea51cb64ea1c9f0962d94628cd1484951dca921d764d519a385f1a68cc850f538a4a8e7543c,
  0x9612e51236cd60a465292a2fd1b40acbb868ce5189d28e4299738d11a269a1e339ea991619a9213d50d4ca262e0ee7ac8449c4c4869262a244d4d39089387a26,
  0x49e92b26b217f9057392185c244b8c268a1532892eaaca5293a2614f13368b922489d7d4d4a5462f4b916223c86da69244d2144a8c8690d2748f34d26991a25c,
  0x5aee0a2148cd2dda485ee4d49ad24c513e5d94e8526a9393a8f26aa39ee5d98a2f451cd4c542890cd54e23ca793d36361ea82ad4a725abd29a56e42829eab4cd,
  0xea4ac16ff3b8a6c3d3948486c154e4a52742513485ce9904f18d4e3a9764a51951a4e49cd13d42eceb0d4c90b2d4fd3b61e8f10223297a5831ded170ee8bd2ca,
  0xec9390a9f2e67a8ed416d24169aa705ddbe2662a125bc89aa23ac6529b4a9a52d431db5b31642a326a878bb8587faa4bb0ff86a0a5eda4fa315051625ac342f8,
  0x34501216738ed4a4e2a92
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_5 : ClosedState 218 (0x2000000000000000080000020041800000000000000000000000000, 0x200000003e022000000000000000000000000) :=
  (br 93
   (br 133
    (chk 7 2 1 1 4 12 (p512 [
  0x92568f2bc2655a47a5cde2b494c950d60ac42b56259d470bd568ea608d325533217f92b2e4aa92a5cab5191dcfd94a944a5168b88b1f245ccd13278bdd2d2e87,
  0x5352b45c7fbe43ca5cb09fe2b4a17c90d2b52e990ad41d325a9292b56d2a47949af42b5255b5092de9395e95c1c83932974992
    ]) (by decide +kernel))
    (br 67
     (chk 8 3 2 2 4 14 (p512 [
  0xf1be3622cbe34c51c4cad41d2911b171123b94656c6c739125e96b199fa9434d32628c5568c55187fa34c53f4d3898fd3b4b186856a4d052f4b517294a963297,
  0xcf094cbe4518b93e62e948a325499908958d8b59288d18d5a34e1a3ac69b061b4cc9992c469a75312a568466327ac47f97244d1954e66758951bcb93fe521463,
  0xad15a7ea9d12bd0ca6895a0db61484ff838689532923dd620a8da268baf512991fe4a91e41c399febd39d5217aad53873a4d4611aa929ca890290bb483a42e71,
  0x1331cc319d6a30eb569521d6ad34c952a67e3fc5f20e51cfd0573a4c4692624cb517e62758ff838e73fc98a42
     ]) (by decide +kernel))
     (chk 9 3 2 2 5 21 (p512 [
  0xd5c849e3dfe25ae7099415a677bfc409fe2b4ff69d4e421ff8f1f2769025cc5c51a9256c845ac66521cf3344c54d3545cc689a9c7702bcfce7338ee8ba8e36a5,
  0xb5285a61d66b210977698a54c353215249bbd2b11f1b05b4ad272112695a3753588479467116c4b9f22d9bc4cd3f27eef38b1e2a5169389bfca689344c451634,
  0x3e4ae3798e2e41cf90b990a269720a16cca8f17d46b11338daa628cc1204a915b2b1427695b2149853ab4b524c22d4f1b2a57a224c1212e73b4b68aaa9d7a768,
  0x3e5052125c90283c84d28c140c345e88f39e0e2652986c9486951205f216e0b134981b23c92a0a41572948b9908812e61a930f94352657a523b69a24e43530bf,
  0xa7153492847a532575a0eed12673c0441ddb0d1ce3eada5ec14a688fb6be62e22e82af4ed21282aaaa4ca4315ce76c6c25dda62a0b0d90a6446884a0f434352e,
  0x9498bd302c10a973a8c98871848bd89ab65222e84a4c3052a5490953c9cc4d5b2918281a9be43ca0a4341948f89a1a717690d46c868da449d65e9f2839c5ce17,
  0x5d1e0f24bb9c568d6769fa75c5c1e5271348456c26522428ba9c8f8daf428cc116f1e63ca1484a30a32bf1e90bb5260fa2ea4c1cdcea72d57a254a1a6c142f50,
  0x1a49451c640ea969c54d5cc1c1f5426d2c236c3456a9a50a5c2e4b2a845b8c8a12b64a5ae1b3105c91f7b434cb1310d569432176a4c8b8e7609da54c8987949c,
  0xa19471716d5f15a2b4c1318af3987551ca48dcd48ca121196094654ca45ccd50223290a1329235073a8ad28e
     ]) (by decide +kernel))
    )
   )
   (br 82
    (chk 8 3 2 2 4 14 (p512 [
  0xdad652af2662e4ff2d8c1182b94b85ec65217b85ea3cb15790f18256ae44bca49c9827c97a43d2e632de3f4c1879395be3611d2e4cd5f13459a61dec134d6aa7,
  0xa8c14ca38b8bd2d4f58c8a12a48d2d4d3898f53b4e70b0b4d12bd4e82f53a87d24812542f53b13a988f14c4fb4c30672a39b91309356af4a334cd12c43d47d3,
  0x7396aa91ce851a634c575a983398b882df5350ae5cd2c3b56a73aa4829fa858d84e9dab93063264d3b24d6f015bfda634d190ad6a60ce469a0e8ca5c9aa32859,
  0x1a7278b87590a970ef7f902c121624dfe9bab4d3908809728b16a58b4c2d5a67b9d7338da7c98897969fa276664049fa5d6a608829ceb9344c19c896a6b6b4ec,
  0x47ab48c890c14ff839fab91ee6987b2b4b512224cd38290785af63215a75dbc275a73f
    ]) (by decide +kernel))
    (br 124
     (chk 9 5 2 2 4 19 (p512 [
  0x145d8a23562a315a0912ea4d0b122ed5657a588a58c293a4c5e9cd822f4b084d62a742b516ff4f88d314d351913264a3304b14850f2123fd4756516bd34d4f33,
  0x78eb22cff4dd3ec12123fc23ef6af11a5498262c3c8495e3065262c9d2669a9c84ade94893898a94b62e3b45bd3a9f9084fc84eb4fca120289a3582424aac850,
  0x49d4e0e0bd6297e7389d1ccbd9292a47a4c2f51e6293b1356849ab4698d3a9c950125292c4d32af0e612e2dac52645843d0542e524a55347a4c2c52639d03135,
  0x17ad311769c943ac8b4c9625f8bf56dbd3a264b12fcad7f89ea2e90af4979ba7c1a69d4987d2a5015e8d30f645d3f4e43d696698fb6149a745e8670f6811a68f,
  0x88b0eb398ed4b9c40f49738a5449a7f13226274c541d2727568eb22c39a8469ac64a21eff22e89a1e8739c92ac552bf116698d34251722d7a1cc8b2b4459d743,
  0x7d31414d98a74ff23d62459ce5e
     ]) (by decide +kernel))
     (br 88
      (chk 9 3 2 1 3 16 (p512 [
  0x707b9f89d2b54998a0eff0d3839d6194f6755c943234e741582a3035ae52e17a9f2bcf615a8b9a6b3a570713e699ec3d89f5690747af44f89f4795a4bb05270b,
  0x4ce62f486c1cc111a69bb4f6af12e86a429d9352360a1fe84a8525345056989d2b4ed49473a4294bbc4e902d320a56a5a929da17e37351ce768d38390d486631,
  0x5f93e937f9ec5c98212ead2e4c187886bb460c164e2f505305ee6996aa71322345e91a8f2523060a5e88f2362e710e26f2652624286b04b94946097a8f26483b,
  0x698971cc5f86e39a144fa3c9949848c3583051a65a972b69de34c83a7e4a21a9946e422651b44c4b93e4cb4c4f9a64ca4c86b060a23683afcb52643269716cd3,
  0x883a5c54a4c9927c5b7f836ab49941e2ed32a64c4b52e45f97a69c952d17e5ac85da21c97265070d343d7e5ea4dfe1d68f21dce731438393225c5f88783a1499,
  0x6d30483883cac5b7fa5c25d1741dda7fa7c5f8ad4f
      ]) (by decide +kernel))
      (br 127
       (chk 7 3 2 2 3 13 (p512 [
  0xba6aad90af41276f99b9c86a265684c90e3c982bd87884a42bd27c8d2d477b042a57a60c6d16a721a435135f85fc853e4f5321831b4344d64289a4ca5a65cea3,
  0x4593ebf25c5cc6d072429913f8988b2a44c612ad41d7e22c82a02894fcc14f89726a9898a69a7cb9085838c54ca7434c934f885b4c934
       ]) (by decide +kernel))
       (br 133
        (chk 7 3 1 1 4 13 (p512 [
  0x34f88990e9393e90b4c5793e930934a5fb694b84cd84b94dc8493e3d96a46abc6993e315324852956a5e9a2a4ad16f22d2b49abcb0a7e0e4a440a2649a2d82bd,
  0x27c4651722e44a9aa1a664ba4d3eb93163689
        ]) (by decide +kernel))
        (br 130
         (chk 8 4 2 1 4 15 (p512 [
  0x8b94247347a4c1ee3293bdd5e41c73a643d97e975a8714f50112e939fab9183370e6459a64fe128f2323acd31a793a9c6d3e0afa9a3d292e4505fa60a2d4ebd,
  0x8c46926a114b49a9d8229283a8caf29c995a8733ac759827eabc9f9fb490a49c487b6a9f075cb9c8392e3d9267e84853d2e5a67b22c730fd2e67e759214660e6,
  0x434310a28d3a50838d2c592749515ea491e1f0e228cea2453a5313a53a1c2760f4129231a85729327a9909d49ca19f893a4c6b468a592237a4c8088d3f6962ca,
  0xeb12e53ceb5fa8c40895a889590ad475902a1172a70a35cabc344bf8ca
         ]) (by decide +kernel))
         (br 76
          (chk 6 3 2 2 4 13 (p512 [
  0x2bd41d0d3448987595c6b45929484b551913539134998ae7282908189a639c948926f3d0d7015e8735a81cd432b8d6bd4f860912bd39cd353929484b53b54717,
  0x44c20471a8929494a789a362b64
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 18 (p512 [
  0xa444bf48ca430730441cca14d1a8f499ce56c49b04e6af25a4c5a634e7e1827334e4e1a6738d89a9a721758af22e869f2868987ea249fcc43cb052749a9e2ebd,
  0x8d344c34e3241e4b3f15a92a0f2712e45a9d211171b98835abc7315a10ea92766606189a44a91cd5e4b8205124f1833352d4e8b7389d0da8393a931128b1164,
  0x1917e898712463292d45fa2449707b578fd4653738d44245613da27295683e9727b25c69a6a99c668252cb08ca8b13b526c2a0c94466c32d839194a636232ad9,
  0x1bc8152d2144d822c221e1a4093abf075a8cfd1473f2b57e4fd8b2917e6285f98b5f45dd64b8a9d7c8dc5e7e236b0afe63352622bca38ca26c146b9c4fcf6899,
  0x4972bd4e3f44ea1a9495e30cfc9fa0f330e7275f8fd15eed24243a55352149fafca5b14578af4cd7f07408ef2141dd4645afc97344a9314315fa8387351abcea,
  0xc857e21c6925c50a628b204b68f6bf15ad30c2389030d12e43547215a9194b52135245ca34cd1675ae6361eca68f63a946b957a7c9a91e75a96252afe2d5e2a,
  0xad351be2e45d0d41c973ad35938438f719969070de9aa3c465d6459eca32b64a13f34cea438874bc6451c5c1cd7327069c9e62999030d10da690e7b21a4355a5,
  0xaf2741ed5f2728c6612e28e52479c457a0e36a744ea1ed6504a0cc41d4e2b920e3c9468f13a8d5088bd2c8525c8ca1b0714650a3d02bf0a33ab1e0faa34393f3,
  0x5487925ca9168979aa8c15d4977a9c465134953551a844b90d44d171691225e6a1f54e8720e5ee7e52c51972735eede2164e41c6d4b823b4456c855e0c2909a2,
  0x3b1bc65282953dc1d8b64b9165312e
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
private theorem c0_sub_6 : ClosedState 218 (0x2000000000000000080002000041800000000000000000000000000, 0x200002003e020000000000000000000000000) :=
  (br 135
   (br 89
    (chk 9 4 3 2 5 20 (p512 [
  0x718ea10de748da794ea4c3c9734253b908a58c89712ba6a4d3b1ed8e1cc56d246d31ca125caf9b92b3f4c33049590a75916b724a9dd65723a467cdc61ae56b43,
  0x1cc161a249b97276860c647ecac993d58625276b0cde0372b30c63bd56297256948b11fab94a52b4b858b1c651b54231cbaae4639721f186589bcf21fa94a329,
  0xb946cc7257052d4de59d4b60c5b9ee88e8c44532509725298e8b1f2589bcf27718e5ca32439194dd1b2364ea848894a796795d3b5f221c76a12b514a795e86f2,
  0x46cb919c6f3d8264a13d9868b13250a1c619bce630d111bced4aad43790511637ca4f65c8cf08e8b2546f39abc8d8e63a5726387b1f48894b2929654c6cb95a8,
  0x47a95a95398a50a53ca0a509534914a619014ae0a6d0ca768c77ca65162848b12a4ae0aa51054aac4588c2529f260a64f66f19e30cde14b494d44c99461ae50e,
  0xaa1d868b2527aa362963222299254a531cf23b5421a276a94b1255723b4f93a4f52dc2999e45a845296e7919d3a7b232464ba238794555d172a9c8aca18ea12b,
  0x38ed8da841187e34c36619cc295a23b63239ae4194ba13eca4a53739919264e93d50e264b2b3d4211988af48d9723987356adc3dcca848e6cf3c85f2dc23a647,
  0xc7264952a4699225298e27699247463d573619e42c41b6
    ]) (by decide +kernel))
    (chk 9 4 2 2 4 15 (p512 [
  0xaa64a944b0c9b95eb1858a332912b5c9622c54230632c74983f5722e4b562cac2c54196a6a8abd41f58319172628c13f509455ea808798ca3c9597254a258697,
  0x95150c11c4c5a6aee1f59e8abd4a492d44603739b824c6f3e96e47a94bba74cf8c85a4fa4ad74c13169b9eb150fa4a8f58aaa4cf958a6a3c47c449530423c875,
  0x285fe28572b72be860c14a9425c8ff5bcad25172ad182f558a4c2955533c609a7256883065b49494cf455ea0f2f51157a9a267a2c7a8c13c96a8fa18c14b467c,
  0x5292b4ccf95097f5ccf51da953a43a57a4a9da8d0a59591305578ff49469bd429ae7190f92ca120ecb97fcac8b9721e50121dfea15b85c91aa52b67ca843a479,
  0xc7e88b7acdc75a2a7ea2e689eb2509b94a8b46d15769eb191fa7c8a53e4429f28aa3e6f2b5b9153d51916e1f8bd4548939cac3e6571757b4c2245ccac80c64f5,
  0xcf3148f2e4a61cc8cae4ee57d0c5c82b8f6ed3fd5a16d3a5081ec9576ab4b94796222
    ]) (by decide +kernel))
   )
   (br 155
    (chk 9 5 3 3 5 19 (p512 [
  0x59c90d13ef545ce9292768d184867a7c143d6924598b190f5ad8a6b514921cde4f9013b56ab38d8c50f54f8ce45ad427d824cc1416749316322ce5296a5deec3,
  0x4c47912994452e31d66678970e95293e31e0a6d1eac58a8ff3b469c9431dea7fb044a5ea88a0a8098e990b952ade5a3d44ca2274b4d011eac70da5bbb444d2f0,
  0x7eaf4ed256572c4ff6996b12d6894a5cbb497172344ad31d0eb10572e50ebd33d671308b3988a8e68b5b95e13211d6a82a2c1e5ee9f0be7ba5cb759d0c535a63,
  0x2bc3dd014cad59e09e5adcc435da7c85ea324f2d4e6d327284a768ca2a69a5c4bb263785ca5c6f436966991939abc4b8f21f56a9688734497286b2f74facc1f2,
  0x91eead508852a5a250525344993c94f344f71d27bdcd9382a1d623acf70be439321f89957b4c529329594f4051943ad48c97274a02975e887045a94b78d93aa1,
  0xc82850a1caf6896a21c46da26f284b92d54a304eb2924c9d61b4bed32370514a4e9fa8486f2760a77a2d6e29e95b4d05305f234d2e1dec72e43acf96995a4b49,
  0x6c9da2c7311e6d256af21e2ab705c97a8b43a5c5c962c718e2f57b479114646297a890da62c55161b4ff3d4e6314bd17a629cd2e0c19cd7b55c9da79eb257ca7,
  0x4ac5e9cc5ca225ecb9af72b45caf9c9178d8f547e5a22e459724f12d92a528f2bdd64b4a79ea96c94a6aa2abcadf21
    ]) (by decide +kernel))
    (br 75
     (br 90
      (chk 7 3 2 1 4 12 (p512 [
  0x161ae40a660c844cd047acb586ff0e944d16b3a5693895bfd767585cbde3209688b0d672919e176899ee8b59c19c9c38a26809d586305054051149c88bb5670d,
  0x2ccc3464cf2b4a0b145994a414a6a5ac
      ]) (by decide +kernel))
      (chk 9 7 4 4 5 19 (p512 [
  0x3ae49d1868f1725d9a63a58676c1434d1e7517663a222ecd35ea1d4a22a83ae4c74445d97289a94a18ed6393abd9d849bdd2d18274b0e5229280b0d133ad9f19,
  0xe4c7107499869d5e8bd2b4c322256b1c639869d10a3a51161c350e17abb2a424d7aaf46856c1c8730cc10e95e9869d12d455870d17a8895a83b1d3e34c9330c8,
  0x2ce527a8c1444f758b0e5a30c499da4cac43dd217698680939748c360acc2e5daaf186589a61347959a7e0a29282b0d9f0d0c11d49d2a58634cef30c41d2661a,
  0x96c4cb18c749c93d3d862caaac9e82132c72e4f50af3ae86ad847d264e18675a64b38f9734196a1301152588b13b69a3f4b13b50e15aed9d8c32c53e5acb3aaa,
  0x9492e4e9619da0fd4c9873945476c9eaa3f44e54394a124e53ae931c4e9fa83982b91093b66a9c8c74ca860a2f450bb45762250a0a76a64c3186c52a23f586b9,
  0xb41430cde88c7e52b320e22b29749422851e2f47eca47bc847ec7d722c2a4d04a08eb63d6794bd45d8bb4c84cb1cbb618c359c7c8a99e459feef96d0c9590958,
  0xb4bda92b1dae0e04b638ff4fb4c608c522532c38f89377cb48f9091e4875897a4f84eac474af4ed18e7bcac76a127ec7e0a47c7aac4ef3b483982b9968ef34d2,
  0x26172449429339852ba45893ab9618b93a51517a588bda7932d30ed5c98273838769d2d31123ea42c38fc1463862a6431949613d4f90992ed69b9ab7490b949b,
  0x88c1c619156393b2b213492aa31e8231e5674c84525863f4f9526572907fa83153f60eb9252a0af609e7b30d8e525354843d4e75b3ad3f1f0ce3a45083e63d8d,
  0xc30ff2c62a56c99
      ]) (by decide +kernel))
     )
     (br 130
      (br 134
       (chk 7 2 1 1 3 13 (p512 [
  0x22dc6d33c893b5861a7390da579a681498c32dcaf234d31a6b5458ed1a25ab4d0119eaf3dd669f0b55998261861c854920269b68ed274c33e87bca54930d2299,
  0xdec333c8b9ee969292552120e598f2b91669149ac4769a631cd3838a7a4eb72c4b5598b7619122cd9e9d03db4d6e449824e43dbb4f7589662759eaf11
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 19 (p512 [
  0x66968da1859b0ca55cc4c982535865c9bc4ea36021762f91e1dcc758837b1d3a2e4b111247a355f738990930428355525f2c706f839495b962b916663a754293,
  0xbc2dc9cba5573e6c2454f994b4c485a6456f79b149484b3b9bde56272b3a2e2357a69c1cc31d61f4b957966274b94fadc47972c18c87ba3c9f22c5d9ee275294,
  0x57c7c68b4c3b501399d62d5722953a545ef19598464b3759ee45d2cc3a1a7c454eb6987523c63d6c57d3e2e7c8379a6b9908f7a480cdda6f0b937aecab97263a,
  0x3dc638a54d4c7a5c05869914a34cc3478bd30dd2149529d6d31d2c35b8c36094d224254e65c8c163b0e3e8392726aa7a4f4b80849d21a58deb914b3989d57c04,
  0x93a3dd1723c9d2c659ca6561a6ed08939ba43b4c759a845256657a563e2dc5e93a63ace02166238d13a56f4ba184a5a274b4c5991e6388f9b898d325293a36e9,
  0x5173619f242487589bd669523641d6246cb90ee439018d93ab70724e96ecf1a2768ed8f8f795ac5662ec4e8eb3dc8b2ed734ba185b31d9b89a84698d31ed4963,
  0xcfa1eceb079a59a637accc34486f166bd31c5bb0e029d09d122a5619762ecd35786988f2366d619f2a533d1611ae9305070c789a9463a750e3b4b133cc319eb,
  0xaeba494a829a876adc8730e3274ae422da661a3cca2e4465d659bb4758d35988f63a2c599fac3aa875ba51b0de438eab950c2e642409d2a5166cf1212896667b,
  0x8ed8996ab9438a0ae4d124e94a32e91a63a632a5a02c30d36195e75c4c61d0d1e344769867eae474a3caf23657a0512a50e9699863f457bacc35c8fd29ae9598,
  0xf6d32cc4056622cfa18e48acc59b4e3616a8994344d1a7d18eb3948b7304fd0535b8be37c1c3b4e953e8268d25720fd63acc18636409d27d0f27b8e969
       ]) (by decide +kernel))
      )
      (br 90
       (chk 8 3 2 1 5 18 (p512 [
  0xc9691b4b5295e929294d191c2ec8b8da5222c45c6d2923af6966984663686b4c8daf452ae5da21a4ea649f2e4de116f71bc21cc1116477b8de3987393d2d86b3,
  0x1ba4a95a69f19e485ee608cf9388b2e48f11b458954393e27d1b8cb0422dea80b3e963d4e92e5a63fce91bcc10de404ed358f21bcd374a3c869524e9a68744b0,
  0xa1a26b1478b70ff699db07224379123e8ee5ba943fda6bd33d1609ed362c8399e3fd2952c4cbdd2d0ebb0f513c588bd449cc7b69916af286218ed3d44ebac7a9,
  0x274a1494a49ea43445bfcf538a4b071fe56d1e50a9499a4e34e3634e524a686eb13341d432e6cf44cd31d683bb452e0e44bfc8094d8da52bd20e1be66
       ]) (by decide +kernel))
       (br 80
        (chk 8 3 2 1 5 15 (p512 [
  0x798e7aabc4c99e3d6e7431a6578b3639731f22b1358cb4486365c93a27c8f34c9d13a5c9668713a41ca523d73171a6a5c6c5b83f50d72486373b7694b2cd9f19,
  0x353b45c69a7df227cb70d32e669d054a5b90747ddb4d12149a2669cec504ed5293e34d6eb5a65fe52ca5c6d9e5545caab153b468aab2118e5c9ef2524af51334,
  0x8e7f94d556427c96721e261024cc863e2e4c7958908829d3a4b992ac40f2bb0729f1faa55c9322ce361a71b1a6b91da494fd266822e60279173215b98e10f011,
  0x3a90eb73142c299c95215ba745793ec71fab916e7ac6c484ad2de0e4fa360b73da7e3e15a5ca9626ff1
        ]) (by decide +kernel))
        (br 105
         (br 79
          (chk 7 4 2 2 4 13 (p512 [
  0xa88c34225865752d3d8533981cede749ea969eeb61cdd71f292495095b447a1e2a7a9d7190f52b64a8fa728c92547d194e6c22df1f3a4f58d84396eed3f61ab3,
  0xa549cb712a7faab4f0ebadaa2245612d7153f4f93d58e2f4b09eaf91f27a9fa7b4ec942c45696f39485d
          ]) (by decide +kernel))
          (br 89
           (chk 7 4 2 2 5 14 (p512 [
  0xb5b88dab4af2de75a757a7322292a26255f28689974ac4268f58d91944e525c8fd83892a0e748de7146d321747ac6cb9548b14a51b2e4f94a86f244b12561a87,
  0x69bc7c97c265195b8bebd172638869725f0fd225784f1a2852453a0cebd3e51244d073a4f53e46397b2517a714c8a53e52a7b18e2429d08cb90ca5c9bc3e53a7,
  0x1fa1fa759489dc84fd4e89d86adc019f2344714853a24ab725652295728
           ]) (by decide +kernel))
           (chk 9 4 3 2 5 19 (p512 [
  0xe91a4ac5c6387abe507929123f4ad3a4f53892a9939abc5c8c7494f93fce922e639723e6570720e489727fc35262e4b713cbb1d6af3d889aecc318e8bae50eb1,
  0x4af911f7697a8d20e3da658e41c7c94b2931d0d2c22ca125e8935ed4115df28f1be564ad730be86a4a3f5726b3a452a562e126bd13c94af6a6cac35972748894,
  0x2de52bb30c76b1e4a52c409da7a8bb30e42a531452986a914af94a8ff4a49d314c70f94cd255d9da295875518e3f54a768ed54cb6269904564a86a3eed20e769,
  0xc5cb0a267abe4279761f9270743aa46198a0fb2183929958f930c1f2a6bfc9d5b98f071f29498f2b38a3e17af94ad071d6839ea568911c499deede9d1d7291f2,
  0x695a32711f275c940e4755b9ac83ba452986951865dc5d2611e42a3e7f8be49adca0b427f8c57c91975a0e5d1eae90ed49a54e63fcf53acc30bb528a275a2c5d,
  0xd9d461977171135da1d4a9515a618b7949762dd722dd112350786855cd6b720ebb7f87cc4c41eb65c8bd4a64a9589497a7ca2d2b10253359d2b7478b94648b2b,
  0xa53e4fab73d92711649cda7112244b0c3454ac70f25c922958b9639a246587414787fae45c9fa7f91e95adcc34983dadd5a9d15a30cbb3e45dcec1d25d6188b5,
  0x5ca33290bd3f52961c4d1e45cbb1764491e5e98e4d1125ec4c3a60e7eae50ea514a3fcf93ac6f5b8bd172b78387d7488383c90226a94f93eadcc34386f24a378,
  0xc4d077f87f97b073f5723f456dea7eab652292ff4a46895a74ae52617a8b24c5da248d98e46d7a7d2825b97ab93d8914ac95a0ebd1d45ca325d14d2e4eae91ea,
  0xe9214a69d62f511479268b1271720f2b29a4457a1d32b49aec47b1c56868
           ]) (by decide +kernel))
          )
         )
         (chk 6 3 1 1 3 10 (p512 [
  0xe6a1adced13a7696e2f4b72d8ed21a5f1da5b9eb494069637a4c7b8f7a498a4cc679834923701a5b0c33dde75837a9687549265791746c874a54abb
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_7 : ClosedState 218 (0x2000000000000000080000000041800000000000000000000000000, 0x200202003e020000000000000000000000000) :=
  (br 137
   (br 156
    (chk 9 3 2 2 4 21 (p512 [
  0x399be4415461876f29d8e3e4ff6988f3fc51d4a63a8c73acc31f06a3b0c59abed60f96998ea733e5655557316b5a0282dbc5b6d74722acf759055652b3463737,
  0x8263a6493ae717574ae95d939faa1828586ab3116273a846297a94cf45e98e2f4c74c94f6b26231cc54ea53176987fa5293b04bd314b4ac241eaa314bd5567ad,
  0x8eac4294b969a327e91960cf45a8c1235ce4c8b94749958a86ba2cf6f2c3514fc31ea25ca1ad3153739fa545a73d8bc14304c547a522a4c5ab88bbae4e31d271,
  0xdfaa31025c97d2f6c28c9535ee7a2d4bd4cbaed6119b09d2b5265112f4889a457a8ea49d2a514ba947451ae4b0a568c85cc65ce24d2db9b0495aa229cb957932,
  0xb5b64d154591931d575cc869194f6a2266c231d2b58b4c3a4fd445a68dacc61ae69318e4b897599a7271ce455a645abc2aee78c98e68c8a932a3bfda64066a31,
  0x752e295a6fd6185559788a3b5d23e46dce11152da51569dadfe584c712e7390d4753241d3d5abfd632d27e4fd1b54efa58443aeea295b264450112d9a911699f,
  0xb49453b6f17661a3a39d7a7d13d25cbb529864c962a969bfc5c8b980a1a445de2ccfd182a8aa7175757a404fd2367592e5daba872cd9e4d5a35ac93b9c23ccac,
  0xeb275ce39d9f070a94d5164b84d5824ce55292533b518b4a92d15853d20eb4aaa554fd475325e82d4c7b491baaa8c9721abb43852471ae987695571e4351d10d,
  0xb12e5a649cd3598a38db9c5eae667a2e13b35445832a686b3d174ecbd04eaf511aaa1a9973c044b89945d19555a62225bda64fd1b195e99efd22e13347972
    ]) (by decide +kernel))
    (br 76
     (chk 9 5 3 3 4 19 (p512 [
  0x1d1635a1c45bfda64ad0f3fc6b4b58610a5491256a1cbdad2a5186c133e3634c27a3e67cb50920a7ec6c96a5d46424d12b48ea534745c7ca131f21268b3dd737,
  0x5a57af42ee0ab1638d330c3898449a3e3586b22d0e970bd30d168daa4619da8396941da637852a7e60d74ed43929c7aedff2d08b7e952359ce6788b212e71f25,
  0x4d52976a228733c80b0d671b0de525118d85d17624a4f1b1d2508bb43a3e0a166cf23e4f64f053f61a2f467a1e0e41589524b08bb2a50e8f2231b8091b2ec45d,
  0x1fee711c9f94a538a57ea127fb4d861ec4450e8e94f3f4ac6f5d88749cbb638a92d4bb459d634c4708e73dbc7f9a6a92ed464d4fd49c16b3d43612ed4445d8bb,
  0xce20debb1fa2a48f3be6a3162294b4c51b9d0f4383da5c7e8d645912c318a73a8d3aff1933d8b14e90e6390f2a5161ed5724e7ec3c94c1566415465dc3421c8f,
  0xf7c843ccc8798682d746197a77a14599a6974585253582a1ec32a31795846a5d76c708e7388b6987b2669fad49fac4a90fd4b9333f516d32669f9cea329294ae,
  0x5d074043896280c3cd35a846c051d3a60a9d16199a4e6993d43e1249d09828a924e2c6133d47474c14628a99591f22254d127462c26ca52525314ad3a56b2910,
  0x35b0853986d31a675c14759775343a3cb321e809fa698af2ccc31f2d3555179a838c24c541c7c9fad35542f4b176c3e4a4953d21e73b4469ac47591661d4e3a2,
  0x3bd270bd3b66a5463b0515e405870f12b6197683830da676c95
     ]) (by decide +kernel))
     (br 155
      (chk 8 3 1 1 4 12 (p512 [
  0xe2bcbda2e57e4d6f67bac76845a9476a74a921e338cf2f44b4790ea76185ea2dd614a53af482ac4768a78c952c333d66405051a633e12689868510167aa5471b,
  0xc4bd33e7655cc343d4733e56b31053e6de454a7bd82354f572032d31c8bbf4cf9da8ca18d62f425d7a58ab612879290c5849da8745d2d8f8a32125460a76a1e8,
  0x4250ebd2c4e7043af5faf909745bfc529a684886a38c743e56c32a6618e730cce2fcaf19c6f30ed63e4e710e82a
      ]) (by decide +kernel))
      (br 150
       (chk 9 3 2 2 4 16 (p512 [
  0xd8e241d1569af5162fc970c12d54a4fd334998e2d562a39d84ecb130da65097f330c260929618d34d4a9588c119462cd5155ed74a89622c4714a94950bb576ff,
  0xbb1a6da8eb4517639275a91149ce72361a3a495594b92930d4f51e28c711764b9255990eb922ec783ac45bda687861aa5158d8a510c9334a8dca439da649a1c2,
  0xd346d15292ed10d4bbf48299f015187eb1c63a364048b8f23d4a434e717e4ba1afd5487ea2cc724e88a947eaa463a5d66c3172524b0ad2a4c6d51bd8e9b28970,
  0xc6d2931d4a0a5689db1b0b59fa5282c359eb32365ca0e0b957c14fd25da61f55920b530e2c74a469c6d76177338095144471574b51732949566bd2c243a02768,
  0x2b9839117793310eb943602e72367ea02949054461a28ceb40473d4c5a9d65dc6d29202aa9de94a0b0d43b3c41d0568a4a1c47b415297698e3f4a3159b0b9c82,
  0x2e450a225aaec5d8bf2bc6f83a1e8287ed7d171765cc151e44652930bf30546578c146cb95285cbad26222b53044995
       ]) (by decide +kernel))
       (br 89
        (chk 8 5 2 2 3 17 (p512 [
  0xf3ac56be6532704fd4aed6997e20aaab4cbf5883b54ad32fc424a7445a65fac50e27b1920afd5559e0cefd6199527aed26a9fa530940426a69cf61280c161f1b,
  0xdf7b4a61e22c95c3d8e1db194141b0c53ac3073b4dde8091143e0a7ec3415ead9eceb828d356ceb4d4359d6f919ee74e9761770563a22263114161a286e9212e,
  0x7b07187b3d0a424bd4b8239c4ef3f438a129f9de7ea5d2621e67a4c56b9d529d15a828b7d1d4319192be62a778aba8cad84ca49a8713f452a1df2c7053aa6c1a,
  0x564951424bc1c60b9c3f5425a94673a9420e914060a73af4848d339e0e87a4a475d2b127e529f25e877294bd1015e9a23bd62
        ]) (by decide +kernel))
        (br 97
         (chk 9 3 2 2 4 16 (p512 [
  0x9d0551a15270ea9721e518a354c9f6b3d844c2443d332ea1afd1db2545843e6252a7ea8bf6564c44c5fa82ac23b4e7848fd41632851fa53c9e3646c972a6029d,
  0xd50f11f2ee0a3b5058691594a8c2e48f76ac49f97687a9cf643c25dfaa920a7e9334a4bea345873a0a7ea8c34e7ea9a9d012fc5fa02a98da1c3fda6294898283,
  0x29276bfe7eae8c739d7b7b49ee61fa8b24c8aaae9fa8d7e2a4c091560cad1b8785dcfd278be3c29ca96991912e69bf4e9162445da7e9093f51753c1482c05761,
  0x9ff0d0c1435fe76c3d624cd3f5cd0f11622d2efd10d519fa4bc05527108f28e369394708aa3a95152ae23d7b3d0b79466b8297b3f6991522a14ed30ce7f5b4ac,
  0x4e722e2e60a76b4c3b50a5be362d8973dc3d4e11c3db4c1ad1267a1484a7e9719f1b11a3f52ebb5185aa5cc746c28e3695b9c4bafc25dfe828a725e7ed314982,
  0x17b7f84f86cccc71fe2a5170f1a6435295d8f7270f668cc7518432fd0f45c6c404e9444f6459761ac7b46c608894297a46c6
         ]) (by decide +kernel))
         (br 81
          (chk 9 3 2 2 4 17 (p512 [
  0xb2ed62ff1fe42a2a6085abbca38fd40552429767116a82976872759e1a6739ad1f1a2c131c80ad4bb52909435554a4a141482905639593ad72852ec86aa5631b,
  0x7238a2aeb0975c98ed32929e9a3052ee1245c34df33b2ee66b10d3455165d852aed6b4560a2950539e5234c3b6aeaac545edce5f927330bb7696b3f9d85396b3,
  0x2b052526388ab9cf934c47aa7071765c88f31cb99fc150e1f2d339f1e22f3b113514cdfa574c72d53aa52be4ed2e5d8ed3e5a615a509daf91cf071cf0d8a8429,
  0x91f33738e719e7398243a3d2931c39d0a9d8ca3454b4c16d762e52e11e4e8bf7597686cfca993a2fcbb9fa53096785cd745f96b572bcd3738c11832931c9aae6,
  0xab94a52f1917e3d9524b9d6579824f50d8ab9c5f8ea3b4fd232738b51f6c28f17e84ca50d3888f4a45aa66e74350e1d6854eb3c2759e1d7152d4c11a24499e60,
  0x4ed294d45c8712757e26
          ]) (by decide +kernel))
          (chk 9 6 4 3 4 18 (p512 [
  0xec8f52852a0e8aac38f2ec279c55a3f5074e87b2752ebd698bf22a01c4295a871ec975faf4a525247919314710368d3d90957e2eaf17229a524a4b93da4dd68b,
  0x4792e853a50e23dfe6b1fa7696b4eceb43c9d9d73f5ed5e7b69a745a883ad4975e82d54a53a1e0a3fc5d4357e2b49705aa1d76639072b4975ca9447a0e7f8c71,
  0x3e47c9c5627b2765dc5c95a2e3b632aa9352a51525247a3437a1f0575a4d5f8f0b12f44698aaf4b90945d3f33d265f8a71ce74c1452bf47ebe447bfc1992e8b8,
  0xd4a1174ab4d62871176990547afd7627e4a4f65d90539d1ebf759652f411a55589fa5e86f52c147ea1b553ad260b6758668f1a605cd550f75a44a75e88f4a54a,
  0x8bf11ea5162a120a528a58caed8e8711545d5b21d4e31d1b2fd2b4782d97e8d98e879d8bd3d85be337334c29cb67f9628ba3c4fee622f195495a1faa716aed45,
  0x3152232a92b57a414d3588b53b4852b54a6f15a6992a49a0a54d2952c5d7623c5896b3b314948fd829532e4ff52aec9353882b9ced2fc9997ea9aec5a9a6eb8d,
  0xa70d589c44552925d7e4a4c123d264fd1127ebd45c7fa763beb675a5c8f699192325f88d8a9faa91a634d5256ac458a4c404ad2e5298c83a54a2592a58cfda73,
  0x631ec57ad5a61a6bb24c415261eda634d765aabc3d8bf49ab480a9d7a4150f2ec5c8e74bb4c69ad433d2e609262d4d1579760ba76a5da67b1170d6972ec7b2bd,
  0x4f54969c342f4a5499a6c70f653c6c5ed76ff15e12eb5304a9abcad6786097267abd261facf4ed29404ff3e47ea0e3c8a14d48d1fa80d4d1b4a59f195d84792e,
  0x2c4c12fc67e0a8caed7b17b3db4c23da67ca1e608c1829d32920a
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 161
    (chk 9 4 2 1 5 22 (p512 [
  0xaadc8a8e78f99e25ccf7b92d5ba8c2cd3a5ca7dd73b0bf43d15297355251663a7e47c316d25ce62534c14c41753d4b8ce989ed4f0f1634452f3f02f53b1e56ff,
  0x79ee15e5d9054565239d055c9ec7497e8884a49d67a5ce725245afcb93d8e70b15ca227c99e94a5d765323e25acc4061e8391543c459da633d8a91164e8c67b5,
  0x20e931cf1776ae48ba325aca47581ce0eed1dab15c91794afc8ba96c75d880d2c5da328fb9cbf6188a99e09ccf454c7a5b168b87ccc3be428a8484b945d4cc78,
  0x4a0c9e0a9d15f2fe0e939ee242f782ae413a7aafc5b39893d6d4b839ee8f4fbac8e9f241d7239cbf1ce88c1cef3dd1e948bf2dccf458f957c588b19094a45ec6,
  0x710d474ec1c95a3257d4b27e95d8d6d3d972f7067a5cb73893a17e73a3dda59aba3a5014c89d316b9a0c9e0a3a50124a8092f1913f83a4e7b99e7c96f58d0947,
  0xe73389ea39d27b0a3c4b96e468b71ecb3b78ed5a9254750973a74849ce7cca416e732bced2ce1e8f9cf374c93d19e2e5375b91ae94ac3d9ce2ed725ad1da98b,
  0x3acf8e8cf23d37153458f63065733ce6b730411ae784a5a67a2b1f1159290fa0c9c67bddf21cecf16d6317e5d9669097b5324eb2a4a84ca6222dcaf242e721e2,
  0x59e2a8cabf074dd6e6781cede5710ca0a423a97a2ecbd96c1d2b2428496280a6a20e752f53a9bc7c8fb3cb2a828cc9dce39d1594883add2917a84a529bb9c1cd,
  0x98e2e4c759c1ec23f65363186ac8ae176892d60e2ecc363876c5511b0a533f16e7ebbc62e1e83a524a45ca52b1a4ccf8292143df2f715e5189d5e91a43d4a5bc,
  0x4f25ca7458e6545735331c3f4f5a9b165c8b4d4c7ea0aa739b0c4561e2c4ed30d7643ced5987391e47d1559c1ec22ed17948b322f0f63d2c1da47
    ]) (by decide +kernel))
    (br 153
     (br 135
      (chk 6 4 2 2 3 9 0xb90a6196b62311941d7abf1f2a70b241ce9436b6b71ea868b13d4e9ad8973b1ea2dedf1b2de54a2ac3 (by decide +kernel))
      (br 97
       (chk 7 4 2 1 3 14 (p512 [
  0x4a257e1ea43501a597f5b5a941445ceff08c88727e1ab5a5bdcadc9c5f98e0b75b1ad3e53843abeb57b8cf19eed445cf1f2a635ab60c19aa22a0d6d694560317,
  0x10927a8aa3628c88a253f8694d2f48dbd4a5c34404d68da227
       ]) (by decide +kernel))
       (br 141
        (chk 7 3 2 1 4 16 (p512 [
  0x534ca3222fd4263e13577a3efd0fd5da3f09a493f474518b1905762656f090bbadbf67ae723e68c8ca2c96c04d33d5d647cb79fee745d4623ee73a51740576bf,
  0x51cc284ed96a32bb09f18f092ecfd76921424a693e5da773d0b7d354a58aee11abb98d3e5dc7c5a91ef57fa222f5d627ceb5bb4c429a65d8eb1733584a224451,
  0xb
        ]) (by decide +kernel))
        (chk 9 4 2 2 4 19 (p512 [
  0x9cd38f873cb6034117aa694d52aee5dd6980a1a2228b8390710eaab9e7eb520e54c8b52501202937398e3050758afc7c9de22c9ab9ca14fcbf8a94d8ecf576ff,
  0x90c5535809de41e929496f26a88d4cef8fa3ae718a5c8a9d3d554860277a923e51d3be3e5250d2928694d1f6988ac1d1d47d432d05696f212cb3f31e0e1de56b,
  0x3b61a435de8e8b57aa2e9641cbf3d4ef31c8693d8aa0e436228b52ed64fc6f19c4fd6e7ed6c4362a88a2e7604f4fe2a44c349c83f24e4286a230747c2f642888,
  0x1f076ad5194f99ef716f54e0e779074369ea487a8f54391ebf21a8fadc8ea2286a524352126535aa9ce45511a0a2eb631c5f8bea33bc5fa3c63a1cbdadc5ee42,
  0xe5e9f2a990286b4c2f5a6c788c1c16f0d2e4d622aef5393e4847ec44bd0cf58d4ab6cd48e9ce7ebbc67c3451962b95d8b7a7dd627cad94a86a0ed34e8bb3bd8f,
  0x962bb7384848773a96498d324ce75c854a2c934ebac7698ebb5e92121cb72a527121a992563a2f4b16e63a2c63aedf25851752cf939d9e2fc39e4b532ed0d1c,
  0x7a54df30175c9c54c4fa2d7e24cd12fe9645c21d1e284ea9322ebd8b52fe1a63d2d765048ca2a2e642388a94e892a653b5b8b75f983132b739bac5491958d4a9,
  0x6a7385cb9d7629ab969869bbdfa7a9f33d16a14ab9505ce889f3010cf5dc345ca3229c5b4ec52aaa3a62aa69096788bd2cd34794ebb779113d44d5ce5e9724ea,
  0x13f19ebb0eba8a8309584f51
        ]) (by decide +kernel))
       )
      )
     )
     (br 157
      (br 141
       (chk 7 4 3 2 5 12 (p512 [
  0xea308769a22678d3869ea808b7c14ed758202b73f60a40622a7202cf87acc779174fcc121dce4fca708cef1de53698870ccbf1fe33ea68bb9d462f4cf40566bb,
  0xeaff4f88c89f7e9eaa70e75b8ef4fc7ee6d322c2de9217253699731fb054b54214d6a22cb55f91f11548662ff46434d6e60bf5ce223013d5d619e474e485415e,
  0xb78b6e73b54e1
       ]) (by decide +kernel))
       (chk 9 4 2 2 4 22 (p512 [
  0xd55a52d373d44308586a7a7a8864a4db5b5bc542c6b62d4d15066216d839bc4463ac6655492d54115c5b946652f6e713ea6a64f61a23e932ada9e975dc7da6ff,
  0x493e33c8d49cef4b5264dc679828d31546f70b72fd262973f3f4c18b59fab7215352d05b89f5d2a6625ce5a90c3c4993f5bc1415ca64a4ed5042c563b5a6f0d3,
  0x25ca93e48c994b594876a0a851bc829daa71ce679dab1868cf9b8b71da68bf5075ccad664642194e59ab6829117c9ea086879b8768ed3a60a7aa4e56d363c3ca,
  0xeca8689fa6286adcc55395efd17a5fbe4f5698931272721cb7252219a276dfcd3c1d370432525c9bcaf16c6753ab621d0d10aa71bd1621a0da14b13db4c90a32,
  0x658c45adca92d57263ace0f2b0814a6b6255012b629a029d34f2916eaddbc8296e80a2eb949894c3458ae65065686cf49497286d549593d4ad6e4cd2495a624d,
  0x34a63e0b37cc54304c54154669c5cef9bbac183654e53f8c9ea484bd9ded33ae3e2ed153ac4555131da6a9ce62e58ceb599051fa5b93f5fa4c9f93f4e525869d,
  0xa6233053e5672720aa590520ad32ce4e77c853a07eed39c1d966a513f76c9459ddb151612d60a1270776c9c1474b39e0e69c5cef5c93d444f9949154047ca74d,
  0x9c8894d4f62e1ec872e663a4cb51169f8f67eb9c9f869eaef0bf9266b20b5b5960e77a4a39df23e5ea49c73b46029e95b24c929cf61161a59a7173bc62a0a56d,
  0xbb1fb0d3b5373e4988877327298a2b1f4
       ]) (by decide +kernel))
      )
      (br 141
       (br 89
        (chk 8 4 2 2 6 16 (p512 [
  0x8d0d44553474ed32643ad9013b59e850bf679cc8082f69879594871cd4241487264dea720a8e8a1435da7ad2d6e33d2918669a65490cf2d47d2172a76c75530f,
  0x68bd3b4769eda62f52d5055506d5e99f110cfb7ca63220b3d31cb9594b9ac6679ee731da7ea0a7adbe6a414cf12b61a94ed0a176c648caaa3d63a82cd69633c1,
  0x52c150150bdc2829bb4c4cad5198488ca56d316e95a333782898a1c9f51d1f88bacb597a4f962a9838af484ade22bf2628299e33cc3606220c33c942855286f7,
  0x4c8997ea849e93e2d49f34e6e4465b1d17a9594b5246d8c8cf52e4e08716e3277d2c4dc770ad4b6789961aa44a8cf2722280a2d6a1628e93246541768ed33cc7,
  0x4241f8994f42b519be8eb09434f64fbb45d9214c61a47c5ec04b2c2622b526e2b69a
        ]) (by decide +kernel))
        (br 93
         (chk 8 3 2 2 4 16 (p512 [
  0x984815dcea3678a580807d2c29ea651b9e0aa1084a7ea322d41739a6bf0679474b5a8a56989cc35054f5313bc4849e9fa9c44a2a98a1c869313a8ef50a8dcf17,
  0x2ab70efb4a128a9054267f191728e8ae5bcc4588c32c4ea5b9ddcea3131519a623cb54752da68b1a658334f4e132733a43b4eaa6a8dfa1df4d1cf3f29b151328,
  0x3f6aeb7a9ec61fac30a76998719063a998731119829fb0d1a6565053fca91d6e6c59cd0ee716a40413ad4ef7f82b61286bbd3527a438ae3310d21ea69f9de752,
  0xe9a60d265aff15b3bd1615286a123f509256a68b11a458c35e8b74ca9ce219e52a2c30cd39f91698a9c779a695908ad9de3ca0a5694a18cef15d2a8b13222d2a,
  0x5486f5a9ccd3135618e65b8b711e43cfc56bbd1f698ad23ed307c5e9866f0a64497253a9447ad25b96f2a501a594da0cc56a4045bc14d34f45c
         ]) (by decide +kernel))
         (br 80
          (chk 7 4 2 2 4 12 (p512 [
  0xea089e9fe7eb1633caeed5b85ab3c84a9e5a8b6b78285b99f4916e679ef314f4f58e8829feb7202cf16e608eae74c88545476cc51f0364cbfcf7133053d562a3,
  0x8247b454f4256e3fd0f14b39a4e90ad5da2dcfd1a27685747cb6ff14ee7292a6c77061da9f31ca739c739fe871ce449cc769ed3216e73c262ed31823dced679f,
  0xe64f97f5316a2
          ]) (by decide +kernel))
          (br 95
           (chk 8 5 2 2 4 14 (p512 [
  0x569ac6eb22a4166a5491141488e2d375b90520a869fa8b26219d6e771fa454a98c87598cfdce62c9ac54890b90f4733069a8aadce7306619ce94cc5fe3f62ea3,
  0xd0b97e8a95bdfe3f44387a543993523e2a448b69f05b20a7b0760f9cd3e17cb73d50e4c4674794d0f621ce62dc9564c875b29b6f87a2ed31165044fa3295c14f,
  0xcf2de3392d1da56ff45c80c3c4459e87a2e809ea870b1679fa9f9315be1e0891b6b611a2dfe9
           ]) (by decide +kernel))
           (br 81
            (chk 8 3 2 2 4 16 (p512 [
  0xb96260973313a85cd053126268a332927ead9d7055b8a534c8d33cc121a82b44849fe829833d8e87e9625a96e68c34448b13461a8fcf49b8eb8f8a986a5532e7,
  0x716a186b12d61230dfe609198291947c2ba9252ad4a48aec1199491fea92728aa0ac11feb5458a5104b52c484a1a4fd5b3ac73a4ae4a48aec121aa48ee951862,
  0x76a967faa56a0c5265497f9fb1f2427ebd47ea0a7acf50d69cb452ca95aa9233cb57ba0a2ddd71911d20a5896af745c82bad9e315193ad055b846c648ead5873,
  0x242a4a9eff5a4a4c150d3a88f9d6b9434d129d175bb4c9e8a6a968abfceb8f96e98890d2c732a4f74256a2e4b78293d416034129680a1a8e87fd2cb719d6f19e,
  0x23a7d5bc732a50943501149a5a0286c148b9867689f13d435dab531456ac48fb0efa
            ]) (by decide +kernel))
            (chk 9 5 2 2 4 20 (p512 [
  0x544cab63e4d490cb5ea3d4a48be5329f7320b419e8fd50573282512a42d45fc9a1cbd98bfd3ed30adcad31478f664ea6779ea8092bb185ea0b5b2dcf566d3eeb,
  0x377ecc4218e64fd0520aa547898d6cf70f11a4e9299899b47bfc2928f1f5fef510d76a0a0faf57fa1c3990f175b90907d476b68f91f7eaf4628890bac51625aa,
  0x274428e6c316d4e63c3c98bfd1e2e416eb687b0c9f8fd2e49227efd3d486c161e2e5dea70fd3a5313bd4f173fd0e13c2327b35cfd1522a8f27e8eab2fd14f091,
  0x2d50f13187c751739d8a31695a9c23c8b82b9d6f3716a56d317e81cd8662bf4be29a2da144ca62589cca98789493239b9dde60c4ea6e2745e4a51520a5f53b9c,
  0x81ce568552d6f87adc4f9fe9590e5ba3227acf29453bfdce2550107367912a72d4bfbde1ea92c684a1e4150f7b9177a8a527c73d2632132b51329596b0f39d52,
  0xa8b9ce3170f1cc43ce7a988d9fa2e8523291538b92d403cb942a970f17211ab68fb9d3a584f558a1c9aa4e49d4f5aa329f0e6b7a5a1324e8ec5299c98a2dce8b,
  0x7a9aa32a6a154b62cde4d51916331534e70f13a14e858789a84f5393ae72df0f3982363a3c234679ee7aa9efd1fa879ef1952a2c19d2b73a1e39cad9cd16b518,
  0x3dd1918213cbe95b9c3198e958b2d656f39e6a216321
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 117
        (br 155
         (chk 7 4 2 2 3 16 (p512 [
  0x12be2e13245d9e58a8c9719eaf232b384c7c22ea358d9eef1662cc33d4639b9e3ea99df011a723239accaf58e1ef7135a9966464cf7b9538b82a6cf8bc654705,
  0x9884c4c645b4c732cd6ef90972bc73a9b3c989dab19676f2c6a98a94e4d3578c119ea134c738c993d9f0951c5c39925518a
         ]) (by decide +kernel))
         (br 148
          (chk 7 3 1 1 3 15 (p512 [
  0xf2dd3f49c39c3df243d478890f7bcc44a90f98a4a1ce92adcada5717849ea4263e43e4e779ee54e32282e9304f749c9582cf4464b328298be427b5b69c161f49,
  0xc9d3173d4f73bca5a9a34df27a9ee77c94a9867d85ee779eb190af445a61a6af8b539cd3ad8b5b1c2492c4555465461df0959c7c1a31751895d856e7a8b13148,
  0x2aaa0ba4f94244a9a25
          ]) (by decide +kernel))
          (br 78
           (chk 8 3 2 2 4 17 (p512 [
  0x9a1439e127c9cd47172a60859fc1e324644660ec5d04994264241d1911a8cd4e3a505192563b63274ae45192b69a6a8ccf62e4850150440696a0c64b0cf64f05,
  0x9e3ef920ec59265253147f06698e7126679cec9c3d09ad892850a4d9e7cc3c4cc1ea71d0929728ca4c59d2b7cb4d6e087aa4ba93578b534d3e39c83cfc2e5ce6,
  0x7c4fc8cbde1f2127e2150992a562f492a8355909199e92b424cf08649acc42b4c1d99e599ce1e11b09405358f8b74664ee713149c3b65680a7b53879092b484b,
  0x54c359073de969587320eb34aebe4259f190f20795bc3c4fc660e69c94594f78ccc413e9383c9c2361292c
           ]) (by decide +kernel))
           (chk 9 4 3 2 5 17 (p512 [
  0x9c648ca96a4a5617ab762e43412d42cd6e20e80a56b749c3d3515b499a65749abb6325054d62d53958d354e7b1716651bdc3b541838ed8c8edaa8b39ec9d7305,
  0x9d19809494f4e916ad30de39cbf519a76315f1bd2669cac8a87328e2e7b9194064f4b256679352567a446aa1826b4ae322fc7bc651d4269239c9980d4d1e1494,
  0x739075be9618a1756e935bc7387a3ea62c5592c65491939d31455425abb445af4466c638a2a9e8d3a68b534ce928e6b093bd731712b9ca6a4ace94d67a5fe324,
  0x35393c1c83893af8afc6449c3d6ea6a6b0976ae48c9ea4e54624d4b27f093d6c60ed39cd6496deadc1cef3e48c9f2f52c2a6a72adcac49495879ce8ccf449939,
  0xea68f28292a321d53520e92af60212ebd2c4a5c7e122b4a58a529638acebe4543b1429339d5211e5751c509623ca4c2461ea8a2d3912245cc424d61b1cb56e23,
  0x3464a5c9dce41ca0e0c9f9ef6327e77cae2208ca1ebf8390f84bb40bf76c1cef406bf112ba95a2298a024464a3d612f90ed88a4a404a5a6a7121e1e57e4e67b9,
  0x3851b9d0f3c8ed39cf95084caf54d33d6b251ea839ee1dacf928cf77c64464f546873c957aa6c04738739db2524a954061e33e333d2c6499ee34df228c714ad6,
  0x74c44e71ce768a6a6b6d56e1e43dee445df2b0af8784cc1d09254a37
           ]) (by decide +kernel))
          )
         )
        )
        (br 149
         (br 123
          (chk 6 3 2 1 4 11 0x1055050f172a131c7b2d43b9422530f8ca6a82b3c82952b10ed878791edfa3f5379aaf49aa7a2632987a6ef9 (by decide +kernel))
          (br 127
           (chk 7 4 2 2 5 15 (p512 [
  0x50765c962b706f4b8e6a98fa3398f6ac182957e91a5ba4c7d3da9e1e43e6e25c6296e25e7e7d43d6a4d4fd13b0f5f867d774b12a5894f0f17624e1e5acfd52c3,
  0x95352de0a9314e4985694a934b98c435daae8475425f82cfc60a228f93f5b8939a8970fa86a3e2dd1f9cd2d2105f4994e544589d52f3f7382eaca46a949aac4c,
  0x2dc63d8cbf12e67e962b4c72c57e2
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 18 (p512 [
  0xeb4cbd0bf10549a35da5eaed8f0717a638a72b6228b894b9ca9ac674c654b2a69cc5d7615abd45c949124b867a3cc72e4bd17aa78c86792f532e56abb849eaef,
  0x4b61105768992d4d34aa4a7ec35661268f92e14d3d5047629517051051faed498e758aec769525893f43d6e5848b34d0f52acc7e9312dcd359af57220a932948,
  0x8fd8c5ba3e4bad77b121445f274cfec229a749da5360a93162769cc578ed1fabf4152612a5ac14fd698fd92c35764e52142490d8c9ec3ca8a8f2511f699523b6,
  0x8ad42456cc65233c6f5066eb37cc3c4250545ee692b36c99215353d8794d2bc84a5c4bc7ec62d4b2a3e4156bada4ab70bf82ac61a2e6f93a45b81dabd9f49897,
  0x7b1a624a537888935e93550521444d3829110f6498fafd8485d4147ec25535b90939cfd86a9d6616351455ea4d52916e85275150f55bcdc9a8b79b8c594aa476,
  0xf6187ea6284e44b519f370ed7ea0a4b884bf505a98cf9ba745b9cc1da889627125526c70b7769ce252a9ab298974a898263a2526b91a65b8b7829d27ec34738e,
  0x260a3f436adc60a645ca12b11da2545f7ea945292ea90735ee0a4fe1298ab21fa76a5c73aba54cfd154c47624c7d25490c15590aca5c679fa63093da9c88a12c,
  0xe49ca2a3f4698fd3e4fa3f552971531ec9e4baee9634c7c95297b1c7c14ab715a1cd535e9ce5ba4c949da294854356ea77e9d210a39a4d15149486a686db5774,
  0x1195ec34d5323c9e86d2c2edf3150f94555e252f9415764f4fd61c
           ]) (by decide +kernel))
          )
         )
         (chk 9 5 3 3 4 18 (p512 [
  0x22a4bd1ec7d18aa38a9292827d9090d51e5a28c68a52b0b9c98a9a5993e5b65a3e9ec84a62a6aec1f613418f88691e4cb9c9f3d64e18a7697b1517a5ca962eef,
  0xf21aa989524a9fd6cbb7cc9c5694a9f8bb28df220a7c97a24ca32f8a33e561928a324cc71bd2a2de8aac6accfd0e6b15331cd63a4b946525b78e98aa2e0f1716,
  0x4f17cb77f96f738b92a625972e74b95e2657b54d4e2dcfd0b13a866508b118e65265465bbfcb30a52649ee73d84bd34e75ecb310759aa7055d91d524994c53f1,
  0x17298a2c4858af93f5192a631c8f11e711f5f3255e8594fda4a2a8688b2bf9590b4490af65989345d3c7497b190e25c94f909d28cad4b6a2a748e98cd060b070,
  0x453643417f8a7d7d4d04edbc875b96263c94408c792871a78c7a0c85f21624aa92ff0f938a747cb1ca7a1216b2d67e45bfd5338c74275f263c95324851527ebb,
  0xfade433116e0b725c93a7a1b5b0a9296524cd263a30d5b13fadade2af5061d6c53a38532b84351d4c4bfc1a2d5335cdc1d63a12a2427a8a5676931dc19d452d3,
  0xfd41428e0a94cfc82a2494c54459214a54f5b9fa872aa2dcfdadd345b94f31d3f1fb1d4565211662c74874257a2fd294269a53443a8c18693adae65
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_8 : ClosedState 218 (0x2000000000000010004000000041800000000000000000000000000, 0x8200000003e020000000000000000000000000) :=
  (br 124
   (chk 9 5 3 3 4 21 (p512 [
  0x19c99f41d5fa59592daaca074b15650ce6c22acc34f4bf4866e22f39948adc1d039fcac819da3ac3053f3b30d7e4ec1cd3e2655e47c2d015590b0c385aae5af7,
  0x5c145a6628d339d464ac1c6296e2acb740d464aa8450c7e722ac6998a75a8c992dc2f49f49df659c1c628d32acb2135430b90a7445dd6939755e4bf4f6c656d2,
  0x20cbd7d9a627a792fd6f079382dcada5afc2dd7e50c9e3e2ac8f11e5bafc4fa8c8190140f227a8c74fc1c3ae069d9431f9f880b4c40a54fb2962052a614ad51c,
  0x84891e79256162c71542df6ad93aac859520918bb4c69cee9617e5e9a65bc5d4342c9d97ea1d5e061a74f3ec62a542077b9e8a6a58f55f96740e861e4bf5bc5c,
  0x4ad11e9daa67aa9e27d4f56c5c4e6b3378590b216a5c5c85d3e861d63acd3499fa4096f179f8d311e8ba22eb0a1908c54ac2c9cbec7ea6475a2285aa427e2a8b,
  0x98c3aca5617370f54ec54b4d43818f54fd392be7ec0c33b4c5fadceb8b8afc0e3e0af34e2e8fd2e17292be6293d13251b4c5d93d75aa475ab49dbf447ade2e26,
  0xb850aa6739a71749dd688a3e29e93aaf3d1d6bf272aba8c9fa3f530eb5bd8e061474fbec81bac81aae93b9c7ab0e862065f9f6bd0534fa04c79d9033f4fb1f66,
  0xfb4c8bf45d0115f0b41d42c7152508e7758a1305f685927183034ec30cb781a76bf04db6903619dafb42ea60fa76bed8e812c6604f5619ce28c9eb4c69aa53f8,
  0x75cfc9c9d6969f6a18819d7793d64e0d35bab257d2c958583ed07c8a9ebf2de80d2e7f53053af5f60fa27cf2fb56857af47dab5223150717a5d95e4d64245d46,
  0x2f4a382f5522796f0342ceba58bd53d47286731717a5485b738797d8755085baa4791d4bd5fc9cb3861a8e93b4c8ba8efba5af6ad917
   ]) (by decide +kernel))
   (br 136
    (chk 8 7 4 4 5 16 (p512 [
  0x693f3ad4326c2eaed7bb78bda894385a3ea611695b0c39919608b18a93b98af4599b158ea2a6a636d9b87d1154d42e3a2c4bf1ce8bb235316faf8954ccdd5b03,
  0x58eb838b334c9f465076383ad570b7bcec43d66176c1779d223c4098e42cb35890b2cd2aed83cac98854b5a7d4657a95ada08248af417e835e9865a9ce7d17ab,
  0xbd8796a2a25a8ef4044aaa5565a58f0f4b5662ed820c12bc3cb57b8790b177aae2a2430b49c4861693aacf775d0c2add61ecb33ad2d13f2725a80ad51915ad38,
  0x968b32c4c77ba0ec113ebe98e2ea57aae8e59e6e58d3777a0f150919fa2e2a49929e4e24e85d3517479532a70b0f785c9d175584fd1f0742d1f1ef27b0bac322,
  0xb35847b8d3839672720f1f11fa6ad283b1c2b7575b468da4b7878f793cdcb7a42
    ]) (by decide +kernel))
    (br 142
     (chk 9 3 2 1 5 19 (p512 [
  0x74ac87a364cace0624cbb2acd313a4c8f52e4f22654249c4fbdd1b3bd56256f79b84cb452b69ace168b83c89a3abd4bf6087bc2e0e41d0f2ac6997e7ba15dab1,
  0x7317bb0c345312cdfa758b38598327cb757e0e41c9d16e619f55213e5fc1cf728d722ac4ae0ebf4f495972f712655a8ca79469e97e2fdef3b50bb47b90f2d56,
  0x5357b3d1292dd1b2f566bf1823054d4c45f5a97ea38184adce69bf45996a69c0c2dc93598f69ec3d321270f464b51364cb04175661330f60c6c2f97f032973f2,
  0xc2dd22d5ee3049ba84d151a643acb35e92b2fca345c4fc2dfa275ea24deeab1a243d52629312cca95e90f4098218274c2dea1ed312f48129c9f0ea9b0d6738c1,
  0xeb38385e96a6917a6120440aa6a13d473a161acf75993552d46b981a7c609d66996a206a1c6c81ca5ce1f5031957a7a90313a94ad2609dee79e85993a2f97a3d,
  0x98585ba745b9a6b906b81cf5ce16f4a49b81b9cd35fa4c5abdc818fd9489fabe5fc0d0747e7627ea1c0ceb49a8c39e363043e93a5eba6167b885d4c8da8c7b9c,
  0xd6a94a4b91fa9d74c2c7e8eb2cce911981a9cf22d43ea3e5c88b274f3033a4ef9e83e973032cc69a63175faf443cd33c9d21fb0f53cbd1bc3bcea2a6ef1e57ae,
  0x1a49b818819d696790b3dbe06a1afc40cfd205423ac5a93a754d847902751
     ]) (by decide +kernel))
     (br 148
      (chk 7 3 2 1 4 14 (p512 [
  0x469ec1858bf31f4f8b849c3e62fd0bf75a2a98a724ed3f4c55a4fd4615230cbd48acd317ebb42cd1b4c5fa478bd17a58b0487acc3069a59ad44ad66ab3ae16f7,
  0x8ab43ed3a9d9dea7a1e3ec9ebacef8b8812f61719296758609d70f4dd1f4ec5ebbe16e929a29ae92c4c30ad2dcd3a6c553985a7af50a5c3e9e8d94b5a4e92f42,
  0x2c47d8b75c8793eaf440e9a739175f94d2f56b29a5ebecef5
      ]) (by decide +kernel))
      (br 118
       (chk 9 5 3 3 5 18 (p512 [
  0xf8393141d1913f8da177b2568d90b83d3dfa41c3e90e3bd073dab5f62b6aba3e39e2a24dd70b1368cc1c568ab639fa69bec7da0ea39c82fec70746c83a8def3b,
  0x9d378a9ee54d1b39d47236a98f72ccfe0e46d533de3f310b121d215b8ab568ad22a3c9a2912436d15e8da3e3fbd91b4ac69a3657c569e39c4192696a323f2374,
  0x95d851bc194739cb0aa654d6359caebe0a146d2b85aef6357ca493e7da175312b2fd1b5ba16b3a6c1c454fd41c83d363639ceb3de3e4fd153f556a329651856c,
  0x92a43d7e9fa3c24ca1c092751d3f3d9cead10659e864998658e7e917dc547588385a8e24c49bed0b0a69ea0ea616eb946d662fcbd28e47d27a48f79fa56b923e,
  0x90f49d1b13795a36b37e92b23def3f2c22ed562c4c715aabc08792b42a96e2ed5aab4643a92aa15c9614dcc727d4f047aad86c1ac649d2641ded22564285628c,
  0x1244345a6b724ebd24ebb18393ada8fae4558ad2be963456d90976eb25a9090f568b78dace174d14254857a9f0b46eb6286ee60cbd56d5f95bf48d97aaf91e87,
  0x69372e7065595929e69a0cafad85e962b7b4c2c2856e5697a242bd564d12ed0e242bd3445bae447aecf22fcb949d3751df62acbd51deeeb236569ee7596e5998,
  0xb1b
       ]) (by decide +kernel))
       (br 154
        (chk 6 3 2 1 3 10 (p512 [
  0x1d2bd0fd5eb04eb29e2c5a6508bd5a8b5608bd0ab7e9625eaced2585d70b04ec050345dd67e98215a46d7efd27b194857a3ed62e7
        ]) (by decide +kernel))
        (br 88
         (chk 8 3 1 1 5 15 (p512 [
  0xf1de5caf42892a61b9ca17d9ea156f513731cab7a8f577d34bd1a6a19269c841778c09265bd35eaad858752545caf44f4ba5eb9c5e9ad5344ab4d5a50c2e0715,
  0x75ea534bd41c31c992ecbd83becef908b56094d2ac2d51e559665d09a7b96b212f65a1ecc116660bbc2ed424ea6e304c77d8bb55bd55b0b1824c946509dee708,
  0x3ec819f65e95ac141ca99de55972274bd13a5ebdca6bbd663ecb541c63a6e7d96a83e045a8ab59a
         ]) (by decide +kernel))
         (br 76
          (chk 8 5 3 3 5 15 (p512 [
  0xa96e5eb045ebae2e304b37ac0c21dfa195611fae714f0f20cb58b8f53f4fb858a3aac9b0d153d568796f1b584c70be87cdc87c7c81b9d6612640a72fd404f6c3,
  0x5c6095e9f90b41d3f90a035322e859d7430fd41d82a3739eafb09553e0e9f966566a21767a4ec5b96a59c3d378094d2f44e87d5eba4fd3265eb06162ec80af43,
  0x9f966870c52ee0e60cf441d3f8da8dfa345072d46994b759668725a9520f3d0ab69a8c55aecb3875246964acfe02e7069c849f838fa60a0227c8f53501306164,
  0xacdd20b3399a71b0baa6cdc69a743acba748be60a3d0e2cc9b304eb0792cceb48696d32dab55ec2c25b1b18a9d8388b524d3644a10411a49b3a8ba950d32ee0e,
  0x8da564eb4ceb11b34eb614358e36ef27553908f526c4e
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 17 (p512 [
  0x2cbb3ad6e2fc8724526ad8b8a921e8547c5aa6c6053e619193f4e926d6e26cb5275022328334d274b85c0c27d4d41df64644989a3cba4fd23d562db472056af7,
  0x447da3c2de0e619d69d16e464bf748b73a57241c8f3a4b74fceb3ea7c75c7c275435b9861d2b94f8fb47a4c3f4ca0fe54c554d3067a8ca9c809154667a49aec2,
  0xa1a7cc17dcec8097220f5749d1b0fa56c557e0b34d93e5fc04b0c544550ea7a5919a888ca2c4de028ca6c42a7c566029d22aad08f80ae67a233813f45b9fa61a,
  0x21e87858c120e56b14d31194550a83b9c60c2c2b50b1f50a3d9829390bec46dd232f0b39c73a9c8bd0e0213d7396b01838e942ca7a374b34dfa216ad41c24cfd,
  0xa5d9671b29f0b7e85fbf50b95c1c5691e2f91b4fe0e45662759822fd0723d193f4c1c08d330cc1182fd9688327ac13ac4c63660a7e5db0c5fa33437389d27cef,
  0xc43dd646e2e7488f1565996ae985c04438ad50cc18da028c874b061629cad2462efd1ce8d9578592113eb920434e424096b0b0af6996b172162e6429d7591715,
  0x2569b24c3e9d7392d71b1d221cc13aec63a6865ad4759d2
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
private theorem c0_sub_9 : ClosedState 218 (0x2000000000000010000000000041800000000000000000000000000, 0x8600000003e020000000000000000000000000) :=
  (br 139
   (br 131
    (chk 9 4 2 2 5 19 (p512 [
  0xb0bb7f962578932c58e2ecfb40b4c2e5766394d69cac5cc0c34c2ba8c9f7f89f73c6d4a34c5da4263a4c870fd96a428a92146d7680b9c47be41fcc749a7e1695,
  0x98bb9e842932d350c8d82a061769320ab11768d8bc818be7d9a687146359165d93d8dc845fa0a415629d738ff1ce7cabd3131c4c5cf0346d3e39c8aa5a7ea42f,
  0x7da36c79684fec2a9bacc718f639d88da96fb28ceb4b53b9e884ae4ff31d1b54d0b9588dafccbaa2a1ada9e9fae70ebcd97e5193d73ad6675b0435da3625b156,
  0xa173316a99c6e762327395ebb2fd1b34e7a3fc34cbb5e94b1b169b6a8673cee6301105455f628e363ed0b1ce42cbdb996f45485a2b61b19055dae4518c71b163,
  0xe13aa6a5ad31770b58a1c5b85da1c9d6987f4ccbba18bb85a94829f6bd5cc6c7e9a634e3ea1a321fea539cbd3e57685a362f451d34e9206fd29b059c87aa2aa6,
  0xdd3d1e4ac58a42127395cabc8b3ac7ea9b334e8b115c9f2ec9363c2c10eb7698a5458fd4853b1a305518332ec8f1770b146415d681adc0feb739d33519169f16,
  0xd5395ccac5b55e9993e459f620a5e962af1217492d7d9d67f1d65797673a842a4ad5ba2c53d5e911d647d4f5da948fa321ceaf499f69f5c8eb25a416336f27c5,
  0x5dc75059dae4a8a72629758ca862dea9db67a3fc68aa25498ab918a2e56db7a77611a69dcf65a15a739ff155b4afa5ab6cfe62fb262639fe23ad358c5ec25332,
  0x9d2458e93e60634d776da5afe52d67163a9c0e7639c5ea75d6831697f9ce2952d27a90c15d6a18b1162eb22e663ae062fcd3045adda64f9ceeb5e93317f151ce,
  0xeb16a7c9194e6c29d126ff1fec7266318e93e4ff1fe69aec34e665da2c68
    ]) (by decide +kernel))
    (br 156
     (chk 8 3 2 2 4 16 (p512 [
  0xebed83190d12d52d285777f8a5bfd3b8aa16186ff609d60c185906b72327fa8d43252bb8189d4dd2d7cc7c585f23f4f95284abf5d27596215eb9464f94de0b2b,
  0x54bd1ff1d2b62a0a3aec04ad5b5f34314b62d3781890dbd477d8bdc0eee858b52e42ed4688b9c699722e60677addd628c5ccd54b474c2885508ca5cc14aebbca,
  0xf640d3323b1b74881c2d1b29aaebed82585031f290a0afb759212a65ebaca6abac11833377cdc4466a82933ae9332030339eee20aae905c2ba5795858226f012,
  0x5349fcd4fd052dd69a3e97a34e6b1549cf914d8095a2e44a96d90a0a80a8c809865cc6c61bf54a7c8829f32d18b4d60becaca0a59d013f5053e4b6c85
     ]) (by decide +kernel))
     (br 161
      (chk 9 4 2 1 5 23 (p512 [
  0x1a0695217219990329e8f97f292ac93a1681a668f5d8b6a9b212fd8e2c7214dd0326681a52f51ff0118681c7d462fd5d10f49df640ce72fd76ad21e81ade62f9,
  0xd2ae89f53e2a80cee062f5092c69397afb40c305dee72fd77312a67da1610aa5bee423d51f8187da064fa557f16f012ac7d986a79387ab0d1f4ad0b11f27c8f6,
  0x49976295570b56c548e8b713d4e9985597eff519ce2fcb49ea63ccc4063695a127a8f560c3ce76187fc3c5ea022555a43d837518e832c7277d853dd45697afb2,
  0x5b84a9625bc6d110ff8d9770110a62becf555981304618fb406362fe22ff11b7fadc7da370526e47e0a88c0d4605e9b8932aca55ebed0947cf50935e96e7ac0c,
  0xd033d4619f7930f5819de4f5f74d93a947d83d54a53a7afb47d864753d5897a2ed03888c325262becc13bc5ea0a5faee3642c879de80a4d1b0f25fa0a8b236bb,
  0xb14f2d50177aec405fe7d9ce2e54f234b57488f5893b2e52aa98d8b510b74a0a9f232a5a9ca5a76a317294a76c5a169326a94bec8fa9e8daee063ed1143ce93b,
  0x1e67ca93455e9304fb0dea80b1e1631c9aa330f7d94b0b57795f335d91f464e930c4f4ba3b83caf55afb4cc7dbd6422acfb0fb4fe045590b4055b29d8615d474,
  0xfb8da1e43e664cc9dc0c95c6d295b9052b4f558bfc8c96a4f8ff88a3e3f5ce31ca6ad30f0fee795880c3ce93f50520a4ed2b5b91e4c9863d666569faab0b930e,
  0x331335caa69d8b99a93b3ee6e29d6394c0c39cbd2baa6a0a837d8e72f45ed34b75d8b127c274acbb61c9c3f4fb3a5861ceef53cbf5d8fb81862becef2dd471b0,
  0x2ec4a5772113d7da0a4d4c89de5127dfb4b32230d0bc985cb0d0ba5c3c21e5aac2c37a894a6ee77ea23
      ]) (by decide +kernel))
      (br 136
       (chk 8 4 2 1 4 20 (p512 [
  0x2ab298aed8243c2635d2a5862b57623d26ff3f54a4dd312b45d8ce957c8b73e50575cac4de76959764ec23e07053045d9a655a76a3528bb4de6220b532add719,
  0xbbbc454e94866ead874a8d0f0a920ef7030834ddfe80a06d3206bb9889bb4ddf3b2ce28df28183ca36bd749a2eb2427785a97ebb56c5db9e6675c7c8d85bb446,
  0xa6738bd30c53eea8abfce743d334242fe9b018d82b5a77b59c53dff1b26b034583a5ff1b28cf9ad899dd48db9c5ec0d77310e93157534e62132a3304d3156bd9,
  0x237355345656799a4e40d1b9b9594dd277c88711ba6cdcbb49c81cd54b010ee3fd
       ]) (by decide +kernel))
       (br 141
        (chk 9 4 2 2 4 19 (p512 [
  0xa9991d3147eccd760ea2e4e94596ec334c8298645a9c618b92860a7e95a4154f4a4b94a861a14a974aac4f5fa2e60abb528adc15d630cbb306620a787e06132b,
  0x6f5927a7dd6e2a53499aa67497563d86a52b2d88ab2d54abd8085baf4ad84cc4b99217d98b8296e7390514669becb716eef9b909564b79893385bac27a996198,
  0xef1fa5e98662bed823ec2e5f67ea06c28a3808e756a947d9fac19fcdc9f8d31d2c32eca3528e96093f1a74f81877dd5610a73beeaa52dcbaa4eb18a14fc95819,
  0xadc0428e7a2fac23ed836851db4a662fb61b18ef3ecc34048ab1f0306b698c6307054551d61dbc42c8453d87634cc265f6749dea327a7eab274a42ad5290328c,
  0x6ab2c4bd7796e43c90ba43bcd327dfe81ae4749debd146b712a5c861a54b9a7aec3a5057fa06b51d2a152849d4ead9de9098afb14661ba5833d10a9e91599a7e,
  0x1de62b042b9327ea9461b23292b23157277c9c6998b2114e52d2723cbe1a
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 19 (p512 [
  0xb90334c69bfca339cb7a790331c69bfd3e56e16ad045aac8d1865ebec618a650c2c61b1d1e1a6e941487b0d3d5bcad4a19c5da84bda9e53e52c51ce85ab5f2fd,
  0x6ef54047a87da3d0518682a8eee4cd37186739f4f59fc64a69294b44a5f7775352729b330e799d6d86579033ec2c92a3ea0529608579ce77aac7abfd295dcf49,
  0x5ecb5057d8c316ef51862f58ea9de47d98761958af49d7f2067dcfd2912931d0282a9cef8c8a32324cb9c7daf66e187294d4b7187059e8d3104c8a5a255f63fe,
  0x60a948ff4157b4ec82d354a4d5d6a38193547c519d640e6eb711975aac55af42db0c4ee06ff9f85496e529833308caf6770334c3bd355596a81bae62e9186186,
  0xf8ea6a8caa42545fdd73d4660a24dea61a032752896a6eeb30d463ac30e3284ccd3b4d4aeca426e7f27d6e2dd1e2e5193d52960d848fa6e3ae5284a034d041a3,
  0x104e9433d465375b9564f9e60a0a6cf53782ae51e2c4c321e2a68f2e5194ddd661c1490bbc99bfd820af7ac2cff16a4672253ca734d0a3ac93a5c3c859ff210f,
  0x515e64f531ea82d8c5f9d685ccc5396a468d13d56ec39593340c819eac33ecbd98b044656e2e4b11219ea56266ab2d4f2bd849ea26eb924e95a6e5c92b4f69b8,
  0xb618adb098a49c8ea5a77d9d757a90b414c340ceb0bd75986b5176bf8f8bd1f75347cb0ca4ef2e67a0eb8fc0d0f21f1d1f73f23b33276bf9b90b20a34561969,
  0x4ed0b8f93b42deb3727aeb10649a9690875cf57a7fbbc529f222e0661ab63e455a4f3d2c5764cca32c5d7310b14f50f529d627aeb3460a24f314cd2d415f32b1,
  0x4ec93a773d207010a190a0a96818ccd4b8a9f230cd38599f27a99aed0b81c7c
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 149
    (br 155
     (chk 9 3 2 1 4 16 (p512 [
  0x1d1d6b59c6c4a4c117a8cba5592c61673a369090b1de81ac52188847ad6af4fc992d75f0af5ca3274ade0a1058ca668dc0c8dbec7dc2d861871142c90bddff39,
  0x347fa6b1d24e9faa34d749611d28c90b29a945b51981a4ec199c44698eb5f9de1370334ca7d1d6b5b8fb1530f2073f29e87b04bf6190f20ac349cd3559032d26,
  0x879fab31fad340ef22c7272b73fb08ff10b3be9b272b6b0ad63b727632d7692caad95bb0cfda22c6c342c618c34aa42973058a43d054fe321fe858aac0cef5ee,
  0x1fb338ed34ae90f546b62671db4885aac8590b43d66b73ae0a584ab7f859a0654c2c85a4e75a7f05a690b3fc4cdff6b1337fa074d61ba459a168187fac521148,
  0x1ce9e97ed32121f2f7859a73327eb68a52f4bdadf270310f42c85d856eb58b5aadeeb31da545fe758c159cb1858af27a524b99f90baec3e0a2cceb34cc34fcff,
  0x1ee82c3d2785ac673
     ]) (by decide +kernel))
     (br 141
      (chk 9 5 3 3 4 21 (p512 [
  0x552ced444a787a8e40ca59d65fab683d1c48916adbb5110eb2fe0a5f2d675a1ea72c6759da87ca56e47ca72965fa230351d8651ceb444ed54d4f28ec32ae3ab3,
  0x28cc3c4ea9ab729abf058a429d2557234cab30640ded3968890a763274a94b08a684cc4288512d642c1618fb0ffbaa3ab48bfa6aa4bbab65acffa6aee673f08,
  0x7dc84688ca909430528e2d69f1d6088fb9d4775a9c10b053f5ce14e479a25da3305296fd5b89b3fc4513626d654a5ce7fa74bb0adb2a534d818589747ed94b53,
  0x22273af66239c7fa9e8788fa9f2998add8627b9f3dd4b073c09530f1ee94d3c52dff47b495323ea7cc4d30ef43da6b191f99a947fb0eb628e87b9d192b311176,
  0x681bfeee2de4e47e1e47c5bc9d4f40c88a0b9b1565ba06c1d0c0c64d977033ecab2725dccdfe40e9e40c99aee3f77528b723aa52c458a3aed2b3111797fa3ee7,
  0xeccd1d60b0c55887dd51d23a82d247491e9520a74bf4bd9fa5bd6d862a58b474c5a54bb2dcefa1845b0e061a252d034a692ff444c50c35da067bc75834f02dce,
  0x52a5c3d275297e2c34354d4b05f54a86a5c3d279896b5842ddfe81d344a5fe81cc63e4ccc54c46054a62d2d1f2fc90d1cb191f98b9eb614ad121e8fa33491767,
  0x4161e8f69adc25a73a9666296863fc7b9ec999eea5133989a656cef2a54b52dde1e524c51ef4d0bebf93890cce8eab07f43d83bba4e1330669a4ea43772ca255,
  0xb05bcc7c315fe778ef47d83215d8479363ad7a7340d7ee72b651d535f9de3bc9b47d4781856ce681bfcbaa8681c7c7fa3f4b5d873aee6654d5b2b70f222bf0bf,
  0x294b14a9de9b2fc76899398a3becb52fe662e67f31ec6bb0a55a9475d97f0317a264bd1d8bd778b5a0ad3ad8c54a8d12f5624c43f53582a52a3bfc7f84d94
      ]) (by decide +kernel))
      (br 131
       (chk 7 4 3 2 4 13 (p512 [
  0x42c34916e5eae64ecf82e551a9c9e3f0b0bb7697a15caf85b1c2552d5456db194d999633153326c4ccbeb7908732e63a8f8bb4cc9b8589d216b129499a6df6ff,
  0x99a62428fb4c4ebedce344bd21276adc829fae71a6a39ce8fa485b9530f1934cc9aebad851da693c153142476c7573530b74ed278294d1769554e22172b784d8,
  0x12d21e90a4e49c14a3c2464f2252d272cca5c0ce62cd6b1d05d8ea3f3b2425
       ]) (by decide +kernel))
       (br 156
        (chk 7 3 2 1 4 12 (p512 [
  0x14d1558d15ad36227a94d828a6c2ddb210a554e0a40d0b305215cada779d24150b7bc64253212065cac2e985a222ed037f8b94a485a067fadc73be47fb1d871f,
  0x2f4fd129a69da535295cadaadd3cef2063e4c7ac97924e59dfed140d6282c443bd43a78ff1f4bd18e3
        ]) (by decide +kernel))
        (br 136
         (chk 8 3 2 2 4 15 (p512 [
  0xd15a879a6b10eda1c85de2dad3ad6ff47c4990f3bd275a5564bc2d2a344485564b8d1304a587a1695618fd216989d29559876c3cfd4151f1a25da0a87bfd4ec7,
  0x18ab1f22ad8a688b1609cc7398239d8a9310f4cd1e0fd2db0b0e1624cc35350b14a5495a748a5828ad588c32c56a4cd4d5457eff8190b59a54344d3558ff5d8b,
  0x272ab3f0faa9c660a2b4d127e619a2ff90a9c7e8478e72c493b2aa3631827c89352ccdfe3fe3e1760fbfcd8926424bb14a2f8fc49a862f9edfe3fe3e2f0f7216,
  0x4cda22ed03568a6ccd3f20ac343d0b0ad23cbf5da1e8597eb608f81a12e939d2d27f217785f56cadc3c314ad5dcfc4c4be7cccd56ff13b7f956a9a122d30f207,
  0x689d284c3ceb10b58e12216b1c2562ef15f56d1e42d092c69fa5ab7216b177d8443d21
         ]) (by decide +kernel))
         (br 116
          (chk 8 4 2 1 4 15 (p512 [
  0x11052f55b2dcb9a994f94c3c4babd670b2424cc4cca4cb5564cd7e2ae7f1d4242fd6f212f3057fa068c90b9394d14d4ba0699a6a426a25bbfc5b9a693c2e3ec3,
  0x750529277d770a43d1f5254f474ef0937f97b2116e5ea3a6996ab917281a1f05a685e60aaed4cff2671d586d224ca7ace7bd4c909fa77ca561ad85bc9d5b5a52,
  0xec878bab170f4757264d6badadc56cb759aac2e6071f03b2c56e4d8b75c92a12b058fa121eb335cc55cfc5460696a671f266a9a13215dbfc5c9fe4a9495897a4,
  0x233031032161e93c
          ]) (by decide +kernel))
          (br 176
           (chk 7 2 1 1 4 10 (p512 [
  0xe1671f49cbf4c4eb5b893c2cef7ec245de925754e0f660d257e30e962f4a493fb6c154b819de1db477b91f5d4a7d8c82b2a575053b4eb5cafc8fd2c85bde8719,
  0xfda7c9d334d52d50c529627c882c0d0b5b8939ee819274b4ff5bc150ba1c7c85a4
           ]) (by decide +kernel))
           (br 127
            (chk 8 4 2 2 4 16 (p512 [
  0x3972344b94a9312e56259d7ead2be3f533988c382a5ac106613a9e85ade1e14e971fb332dc294b92fd6e2a299adce76089b58c0d0b8e8b72665bb0cad42e3f43,
  0xc40cceb78f8aae4cc313d5d89d628bf688bba594f5cade4243d032fc9890b90b055b4d172a78a92ca54956b3a9e0f74b29b0529a989cf6753d4ec340ca59a26,
  0x4cb389ea3d6b2fc96c2c2558685a5ac117e5ca16b78789697f4b156f74f63a2dc4f5fa5b97e94c3d0b1527aa1eb58185c982c32849e93d509825cc760a40c82b,
  0x49afc508a125250b134b1873d3c8a7a94d12a4ad4a8b75fc0c14e8f2dd86143495e60a17c50b04975f9ef1d25231cc17bc2c8287bd9d3351e16216954760653e,
  0xa920a4aa4c5bad7331f24796e82b12b5a9c
            ]) (by decide +kernel))
            (chk 9 5 3 3 4 17 (p512 [
  0xb09556cb6e1c82c9e1f0b068ad6aa9430f3ee0a7bcec4163252c68c161e8e96b85b0dfa4d499d1c573f4848b385a629d877a1eab42dfaed21e859828eb0e86c7,
  0xd652905a4a1695216f50879f2914c51da4953adafc2ae3259a167abdc5f986628c55ba624c4ad52cf652fd1268287ac2d1d6197a15a68abe19e32848f754e0aa,
  0x664f45fccd058790f858af1755e4739eaa22ccc58590999c3d2a5455d4b533ad94b39d19475de18a5ea327aab6ab10587a54ef7b9493b5194251d20627693052,
  0x4b322d6e39cb760c2c39c8b879d70517749bdea628eafc0d0b29690a9ab920647e167691973ab42de3ea395542e42c123a40dcf332762ad6e60bbcbbbde53432,
  0xcef14fa4ca461ae616c10c643d1f5b8eb849de5688e91f82adcad8194f51d935356985829eeaa894996a6af925a9ab9c43d5613ceb3bd6f0924319242535623e,
  0x484baab677c2c5382fc9a53a430f42df242dea2adde76ca4909dab91d70511e829729490f1a3293d4b96189525a82a3
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 143
     (br 133
      (chk 9 4 3 2 4 19 (p512 [
  0x3888b9105689ea344b996d2c96a6ab123a58d244e70a7ac65822d4c125cada928cbb4f99089b25c82a329f12e5c8c12e4a88ea975a93782d3484a429cd6dd2c3,
  0xf51d5342bd0f41a373b21eaea3a476332913ba993e81c148d9d7354dba4828f92ce522e4c5938ff3e65a1fcbba18b33e6722028cd25350429bd5b8296ab38d8b,
  0x7640cbd8eea992a40d0982a32bb438265094069a4e60e4150f4e5354a51142562d32f4699425c92abb578812bc9f176698d33ad721d66f2648794ac4ff4b9032,
  0xa145baae87a0c9da9e56cb343dce43df299304849099ba6b034dc1427c9d1025c93a54905ada941ee4e3fc1d6e2e49d464d37591d2dcff1fe951fe399d683a65,
  0x780acc5849931e5aa9a43071015b93283d35a621c8d982305074cb9c83be450add762f4c155cf916e9ba6b431a29bd36064b4878916895e5dadca68735ba3a83,
  0xd588ff645491a2ed3e49c8ad779f35529254d5b50edb2d90a542f6023b496a4eb924e9d31e0e2dc87a6e4fc6c60abe8646d074b5013e4c1a691925a93c1d2e0b,
  0xf58a3fd4f15aaba9e4ece4bd3e527aa9510b1569db5b14af92f66a5247c8a5adaa36d3465b210d3176f95290976901575ce3444de3688c25393d47aca463a532,
  0x83ab575888bfd3450b0aad9eb378492729b1d4e5074d5722e5092b4f594841ab663bd4eb2e4ed96ac4778ed0eb3fcef2d4f242ab4d1a49513bcb73fd723bcf92,
  0x5a8751f25ba65423fcb354d2e41cc116eb941cb483887ca539a694d4eeba46c8354cff968b325c5e96ea9a0ce75da1ca49d67a8f513a7fd2d6e2d5824dcef1de,
  0xeb3d4f940441e3b3b286b0a36a69eb29101a1aa61d68d2cc99
      ]) (by decide +kernel))
      (br 129
       (chk 8 3 2 2 4 17 (p512 [
  0xf95f938b5a9c83a5ade9a132a329eb330c4a9d23a4fa62e869b2a2a69a62e5475bd2d3f0526a28c2849d4dadca9af57e6189b05ba5af6b5ade1e13a60a860af9,
  0x829f8e65aa6cc29d24fd492ce534b5b860a6ca72c41157949d774dd82475372ee9b2ee2a52c9b46d66b7a18b54dc93a7a49d3d6093774b0c2eede666ae46e6e9,
  0x8a94b1b14da5ce5a6ff2f4939668aa7e9e83ac6d572754a2e474afe6a3a57916d3726b151328eb05fe18421eae8da8e9bb043067b1523a2389d5acfc3dacc4dd,
  0xc19493b4d2e457d295cce43bd6e94a869c87aa7a98adc46936c11de998e84ab0cb18489b3d42dd8631c5461a5c60a2abb5f93d3de6e52ca694d
       ]) (by decide +kernel))
       (br 153
        (chk 8 4 2 1 6 16 (p512 [
  0x228cb78aa62304a30b64da7d6a5f90120c4c94646ea6b52fdee46c88a36c787911738b5a1ef7424e79fb0c41d4a7594b2a6bb49d373ac9f9d69d7394b50e1ef9,
  0x7e0e2dc834050729da622a88a62ff56cbb8ff83a2ad3518908ad9cbfd4316b9fc1c54dfe83c457634c8cbacbb13e34cbbaaa2b071d65d9df432631184b9c8da2,
  0x4fc6d4b2ed6e237154067628cbb22b3b9cb4c4f93b3050718e46cd31f51d5aa6ea57f82fd216993651bfc8dc3d6f1105b909486369ab4dfe7ba0eed1daeb09fa,
  0x5dcbf0b739af627274a36a541d6a144835faec28d21529324d89918ea5838
        ]) (by decide +kernel))
        (br 157
         (chk 7 4 2 1 4 12 (p512 [
  0x28e8b38890720ea52c48390651a1ddaeb1d27391b2fc90a2ae74460a52c46a02406628ac6c56856afd6e2b5631129698af6bad84909558aab7397f88ace5ead3,
  0x39ef050bf7fc44439fe7b96aed08582a622970583a2ae70f6d385fbfce720a8ca2280d4d4620ee7a1aec2fcb55e84ac1dda94a2277acc5d5014560e50c9d7ca5,
  0x90ad44ca2a11cbf8
         ]) (by decide +kernel))
         (chk 9 5 3 2 4 22 (p512 [
  0xa8e9f251c5f2e44856f69a329fc2484a5246d072cd7f5b0b9237212751d8395f243374652984896c1c56c253288a03432124b5212429d83982949299cd2dceeb,
  0x755f44ea560e414812c487265424a4969d458a8662a30bd4293263cff3bd5313288a4e45bc8c10a5a9bfd0941e42465350c6ff41d0ebb73c6c263094b521445d,
  0x20a91284f6b714a5b55b2560a848bd98aa69f11582a9c5293f4e9328493f454a54e5362953f4e54e454c14c50ec3292304b92b5fe8494715b098a8412a499242,
  0xe0a87bde523a42fe9a2b66a2b6d39cbfd051624dd534d586326c3167534fbdc4d5317ba0a80c3c4e5fe769de49d21a9a8eb7888992c483a0abd31452a2a9893f,
  0x14c8ae2858250d578a8d32fd15ad95b98bfca997760527829da98bdc76c3e6a1462dd4918ea4a94a4cc5a6548c34258a30549a1931295deff1093bd6f0f1273f,
  0xe3fc415fe5353f87b0c61acc29d21ba8ae2b6d326dfe77adc5d6a6a394d7fab4a3aa64892b07242284d3b884b5425ad2e0e27cb760dde41dee4f60aa376814f2,
  0x712875329a60c865ac30a4dbd578293234cb52854a4051522aa527ab198905294c5152b526448932d3146bb17e69b0e5ab7186a18a7a8f212c44869b4b69ce5f,
  0x3e20f2d49d6e2a64fa124162a98cf469a8660a628acb429ebb27c5bc9b5d98e4fcb531698b54c469df546a1a94699624ca128289d2034d988bf5f461e96b5aaf,
  0x5bd535b4990994b54f2a65aa9ea52a6b77f83dae44cc04ff27b5373c1ce93bc8088ea64e740490b0dfe948ad76ce45b44daeaa549dee748f71eebd30d
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 142
      (br 152
       (chk 9 5 3 2 4 21 (p512 [
  0x4c0d379d8adbfd1b22a46d7e9ede47fcde661ff4346cc7a374b87b9c638b88bf45c6dfe378eb2e2af97a9dde4b37385cc6c46f1e59b9d3b444bd5a8fd445db07,
  0x768dbfcbd749033de323043dd677fa344550a5eaa58b1107ba85b14463646cff223371fa9d99bb45a9727f94b5a4819fa40d71bcd5c42cfe36284ff9b850e369,
  0x53a18e913d4f96a9bd5c3a6872d3047ea9a2c65b0f1297ea364652d2d50f46d4a43d82f71830399b0c8da06b385fbfcab28c55d645ad9d6e0b13f5568d6191b1,
  0x1469e9565297f4d2c636294b5aaf5b454c199aec5ac4a47bb5aae5dcfd4d818a787ed3ca33154da58c8d6d7e2c67a74bfc314e97fbdc5a9a7038da6e2fd6d55d,
  0x4c1588ab285462de7bd5d4f2da629574d3056a17260c0cab2970f53c6d4721e8190353860c6d6b3f4dc3f53fab95754d463f45ba5b1b5a5a6297438190360ccc,
  0x252a6d2c0f2a56993d2b7433dd562ac9b3a
       ]) (by decide +kernel))
       (br 158
        (chk 7 4 2 1 3 16 (p512 [
  0xb0bb46e0675cedcf071098d88dcee0eed094ae54a62a2a1465da2d05748e9878bb28e0e9bbfc819fe8aa9a2aeff3dceb8d89a9ea87942ff749532d51939d8333,
  0x4dc4a54e9bc9d6952d090a99a77b1cdd68dc3cc30eb81a12415d2bb94620aabc0cf730d8319206f510329636ef2be16f1b9d91
        ]) (by decide +kernel))
        (br 155
         (chk 8 4 2 1 4 16 (p512 [
  0xf6198e16987a32c354d820f760b0d2e25da63062a10ae92d4c74650f3f51514a43d8651b06661861829b2ad630b49cefa1860ac4793ddd6182e959cf734e76f5,
  0x3cd114f2fd7af788849d4d4e57382c2d5334d434cd0961ba45f9ee518f79faee1d282adca37590b4fd6d03eaf61675bdcfd60c642e6a7aae1660946779a6ff10,
  0xb926659c6d394445ba2309166888c52e5564fbdc8da227bc84295cea30b35585b97ab313a52b4cc1a78ef6884b8d1195670b3ac2ddd6bf82855d
         ]) (by decide +kernel))
         (br 140
          (chk 8 3 2 1 5 16 (p512 [
  0x8adc85af5077482fc9f73af688c0d473b216479055c95342d4343d272bf33618a327293c15ce16685c148791ea7a7ec3206e7948a494e99bdcb6a7699ba57ac1,
  0xf473aa2a3ade4e30cd314ae93443c9524eadca394acc7593e81841c2d031ee69a06b93ae73072167e875c1cab1d6a1a1659a0eb782881c1d7e40e2210f53e168,
  0x7e889ee39d467485bc9e0aeb073c0e661726896f034cce90fd446078f20687bd67e41449e0a88aed0f345d6a5074d9e6643e870b18e7490b50ceb9c874bad033,
  0x24e28f535f67288c0d331
          ]) (by decide +kernel))
          (chk 9 4 3 2 4 18 (p512 [
  0xf4cdfe21f0342c51e163f6063066b4956d3361877ccc5b87399a6a12e28696b19685dba48b4e49cadd5629260a0e77ac56b0b1354a5627494d4555b99b0e86f5,
  0x725dd6c7b8e92168ad2d3f828fd7691b73d267707061306924e60e4b46092e838d13056a74957490bb7498283d3d623f4a4a9e34d574713264eb6a4935526073,
  0x889cec59c859926a68fae934459c6cbb1da81a0c3aea6629d34314b2b2ab94a75b4cb585abf49939032ae7b89f2de3681ae463a36748a99d31b40d7343216639,
  0xd4d53e3743312eb968859d7431da888ff3b5623fe435b045c14ffad8abd6d2da1ba454e1634cb52863622c5aa5a73db476a16d1ad8a9c14b897b1ba1a06b91ee,
  0x1931754d7f9d21476995ba9bfce98d96f54dd6304ff0b12f47f96f2a4ef8f216c76982de0b4959c6c73c3c7498e7fa9b3f1fe3b56290a0a2e65ad24e91ce85d6,
  0x72664e4bd55c2d2d216ff0992ea1e9696a285da739333a54984c843fd4a8a9664566675a8c74a2a90a5253cff8da7693855b4468d3e1e16e7fb44655aac686ef,
  0x1c14a4a6693c2430e3685a1e30d0b60860cce9a43d2eff05db4c56546e754d0b29e3e972b38d8b351dd63fce72dcfd8191b1d24117663a6caea36d13b4e79d92,
  0x43c4b636858a7c3e760faadaaf0b9c8a746e4e6
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 144
       (br 155
        (chk 6 3 2 2 1 9 (p512 [
  0x3bd113a4939d2eb0e97fb0c76a0afb16d3b4f7414e7758c12f44ed3ead3b5f7430c17d8e9a384ca930513309739053ee7218305446771b
        ]) (by decide +kernel))
        (br 141
         (chk 9 5 3 3 5 15 (p512 [
  0x396262a1e82b05f60e64d8eaff0d350e5a4e8fb9eb9c7384fd7651bfda6a189b4f8b385a944dbde0e26cd320a559ce51a94829cec11a660cfcc56190730dd295,
  0xf5fe1a634d0b58bfcbd1367fa169f28ea987d15ac7aecbf42c8b26dfeb7adc1c39e1676801d5d9054aff3de7a414a4cfced05db4d5a52d461feada99cea51467,
  0xb113921543759464db9d3e4e45ccb420a85dbc82e4d724fd472f94d41672eb5b8d331434d46b90bf1fca3698d354d37491721a73f4ce924dadca694da48b15cc,
  0xa35293ae729a2c4e74ea7c1edfe73aac1250faaab482af4a4a323451952982c329eed7dcfc2f52d3f93f264a113abf1433fa325fa8c8ca6dce173051363de16,
  0xd05bb8b95dc55d3d4b1324d55a53cd33dd3e14d5753139215a28cb0d4a3b5d61de61bfcb12f5822aac173bec69a66738baa930520a76bad4f3bd0f8c868942a5,
  0xf1d6ab1d699a945ca92b38594d3de774312d7b8ab778bb1deab43ca9a6677d6e7ae916d82939554879df77598ed1ce76a770f3bdd642d0560c643b4ef7fa0a3f,
  0x2cd33042a969a60bfce7039cd320af2a57f9ef3d0a6aec9
         ]) (by decide +kernel))
         (chk 9 3 2 2 4 21 (p512 [
  0xf73d52a6a5be0a4f5db1920e5b49d4d6fa76a0b3910b60aeeef73d0c93a5a6389954e6675875d4c5f8c363956e90b73155515aaadf4aa98a4bb1ce985bbe8711,
  0xa67aaddf2116ab2049925b290994cd5a60ac5de56ca70a54f54955a52ef1f684c649ea2abe8d177aa64ea52b71eea37690b07d2a6fb2ed339e90557c6396c1c1,
  0xe92c5074b5ee4b51926ae9424b7619392da4093aeb0b941d3985a4efb13a55b171982861a16fb41c49df7291073161661d4c42e0e5e55a9d21e43d4f7d946ab2,
  0xce7415f69d8390b1a285d3c56cb6ac4b6d2da62b47da74abd6e66a3c1c595a699bd5ff3916aa692d758b7a9f0743cc115a8393e4a69e9aaf5f628eeb5361226a,
  0x593a53554d616e913b3dd471734f858c19387d14f858a78cab439e2aa37d9ea2aa99d356d1a67b96a63af48cc1427d8ef9172e71ce998bd3dcf94154785858c2,
  0x943ed27a77fd6e670713385a1e3fe7a25b0b05b9634985d3582ef1ee73a0a2dd472de5ca8e274b999b9c5b55f0b839db1914a849864cc4cd6e7fc1c8394a5e8b,
  0x7a1495d983912d53214669a1c4da656242cbb0ba832e56eff25ab89025c8d33167a2153d4eb9c629722e5ce7baf47f8a527d2a12afb34eaaf9157077529f34d1,
  0x5894a4d8b1a6cc5738b7a6c9352ea61752d25ab13e5a6fb20a4155b5c902eb9f9635655b85814b49a6aaa5694920cc15e9f30b20a7cade4e524b716e7babca4a,
  0x1a33b49ca30c37f9625ed247c97b554f499d5cb716e15b7fa645b5ad7fe254d15a
         ]) (by decide +kernel))
        )
       )
       (br 150
        (br 141
         (chk 9 5 2 2 4 21 (p512 [
  0xa524ef3fc4f9da5e98afd4447e96288afc15ede5d93d3b5faadd2e621378f3449f27a5fbf464e0a9ebed3554c5fa23311daef20e7f90b295357e90776d2e86e7,
  0xa8fda58a54567a68882db52756c9398a7ed25f617a589224cd2482915a49dad13160e16342d4983c157228e9396c871fa859a64154b4ccd328e930714a8abbd2,
  0x4f49c5d8bb51e9651d7eff7d8fb1622930152aa674bfe7a2cc73166a93ee1e4f5a1768adccc2f622c52227f9f7531015fdff7118a52963499894352d5b85b0c8,
  0x3f652415532b33150cef88adc6884f5fefbc5852cf4f79989dcc53d2c75b177b0a4e5867ab983bb47f8a553d271534569e41452afea1aae9253d7eff80852983,
  0xab33add3111fe2e56d142d182a2a4142860afd2deffa49495ec9cd1d3b14a8390529486314bb4dbfca3a4e87c2e022922d67aff565de2a73d17280a2cb12d662,
  0xd4c8b93460e41ceb0a2a697ab9a48954894d4e4c1528a49bcd11825253d7f97afb2e2bdcc62ab1153558a51329998abd7bab217a5a97663a660a3dd624cc80a0,
  0xad7b051a67b8a394b0116f51e034b3dc5abbd7a3fc5250f829ff0155c2c525f620aa5286ef3a5fe85cd455ae2585de9e9d22e4bd1495597afb82a172926a12b6,
  0x2a7e84c6964da027e98f493dd4a1ee9e96aa53a532ab047b4d72609535257616b013ecbb1a25a9d27ddec405a67e89b7d953a1d25562e45c8e92e5169da7c5ca,
  0x454fd34d4351c5d9718a9fb3d3dca684f52e
         ]) (by decide +kernel))
         (chk 9 5 2 2 4 17 (p512 [
  0xe57dbec74ba1c2c7c8619fe9dd0cc560a720d126cb160d24f78585fbf61e39d0f3dcff2cf0b7787f8ff5bd0d390b1a684ba66ffa19ef0b7a8fd3ee7a34dd329,
  0x1e1d6b13ecb993a8e15f27a589941eb2c1a485d3047cab42af01b1ada77c45154ecbb09f3fd3b8a96188adab12dea3a7687adb050ef87a765c9ea7fbdc63cff2,
  0xf33314bb78ed4058e20a9d97b275c9fe2c6ab9eea5c9ee218f3b4450143eb649c7c8f93de4e82a8ea5bf4ac963564f752e4e7fa8f071fa51d5917327839dead2,
  0xa0f0f3edce4443de223f51187a9450e2a31c9ebfce7878a943def313a460a2af5222ed619434f49e92a2873d3d5870f3ac7fa9afb41ca1a2283a1ec710161bdd,
  0x1565b8b8c1d4d50e9627d439e8c134cfd3a61e4c50731cff1623a60eacaecf71eeeb8893d41ca685fc1cef43d6f150f798c45da1ff0705b98aff83c54ef2027e,
  0x717f20e8677c44a9c3e4eeb1019c8ad88a7a414fd3fd3d16e63ba474ae61e938e73b49ea875327b2758482a2ab975862bfd2714d939ff430ed559727fc3df73b,
  0x9eff14da5a8f433152739e0e18280d9d3d15661be4f729e83bb460c9c769567fcfe1efb444a4976a3a229f953172a9adced172a9b9cf7222b2cfe1e28f431730,
  0xcbb1293c1c30cada18c4a
         ]) (by decide +kernel))
        )
        (br 148
         (br 156
          (chk 6 3 2 1 2 11 (p512 [
  0xb4329a6898a2aafb3d52aadd3cb90b0bf5d27d9818297257563373bc4ecaaab5da608b9a6876aaaa7bed3777834503917ac548a95529ec2aab152ab057d9d31b,
  0x415f
          ]) (by decide +kernel))
          (chk 9 5 3 2 4 19 (p512 [
  0x194d304b959cdc2bd0f34c4da647d30dfa75d6c75bbe162870510546616a3af45f98e9f9491ff4382a32464fd85aac2667aa4ac42acbf7e8ff9ea628cb0e36e9,
  0x517e29c41a763ae6f031d616eeb2ac49d4ad31a6fd5fe7b0f8285994349d55a6a9e49da63dd4f55bd5051ef192e4183034cd16418eb2e5563acc1578eb6994d6,
  0x5eabb19568a698295584ad7ec2c18a5daac2acf7a1b0e1642c2fe064de174d4f4fd20685c9d195b8818a5122b72c62b4d3f5191623fd7d29ebb316867ec2d5af,
  0x53143a0ac173c6c5c90e2e56250d2a53537849031d629f615e9eebec6c82abac18c97d14b4d2e4b17d873d253726e49a874f14da1c247c8b99a34d55686fb091,
  0x23a9fe769ec518a92f6e2819652325d568bda4c542ad1e989f642547518c54cbac988bd8a93a3f60a15b15238ef3f6ca5acfca4a7a988ad8a8bd2fe3228c5ec6,
  0x253b53d4f19828f760443cef8c9573fd3b2947ec6452bec7dbae7a3fc51d5661aa6fb3dcb546687752963bcfb30ee38b2c28296b3f0ef4eeeb33768bf4f4b10f,
  0x269a9e93d5698a11a7edd4c584a2a5344695a5f58a54a87154f5f610ea6d2d3d109bea7ab12dca6ade5f53d4eda629e86ab778bd0c19e93a95182d12ea3f6925,
  0x4897a9d2a49ba66a793b5767e2fd827d27ac57e8c69fb271827ecdc3ed317ebb440cfd3064e4166e3acc128e66e7a18c13f498a9e4ce86ed56c64b0ad611a52d,
  0x2ceed8a90339d3d18681a871560cc45589ec3dfa5196e17629298c0d3387bf5437394d182739a73328f377fbbc2ba832f453946e7819ee204828aa5ea62c1262,
  0xc3a697b1539d0513d2fe1e62bf458d4d4dcaba1a1e7e87eb9d3b43c7eaae4ead0f940d5a5b856be43d97e29699b0cc77f9ce276d362881bfd4f56bf61e
          ]) (by decide +kernel))
         )
         (br 152
          (br 124
           (chk 5 3 1 1 3 8 0x43d4d206759f687afc8895f879ce7da0e951d6f714e4a95639e1f3d (by decide +kernel))
           (chk 9 5 3 3 5 20 (p512 [
  0x38b0c1d373de32424ef456366456d7ed0c3f5579e9ef4d119839fa2d51b7bc46661ee5faaa9ebf43ad567ec45151a7092dc29e967bc6c8caa6889f65dc1e4eed,
  0xfb8ad0c1fe8dab62a29f197ececa7ab27b94b3f5838d91975cfe0e107074de22425594f4ff3dc584c2a7ab91736d8cc1c4edf67b90755cbda7f593de36fd1f68,
  0x7e9423a8fd455595eafc569827e909b0a373d22aa98ad4f6374b73c9c4edfe3f53b13fd1b2ea7d2c8cbde36296e73fc639728cd4cb69725b909a98b0ae6322fc,
  0xc548a8bf7ea124555d8191b75a0ebd0bbd6d6fbdd3667111d63a4559d767a98ef3ae8e59cf746c3dc3d865ec80bad372ac80c6d6e3f4a515d5655ab12067d91b,
  0xc54e36bd11e8db9dd61ee56bfd832f5011465d56e5ebf4ac9fb551595d71a3fd03ae8b7688eb40cd353c55199d95332a52c64afa377521e7b98f5d59456a06b1,
  0x3eea1ee59aa4a5d0bf47e8ff62ab43de9e9b861bfc61bdd8a5cc77af74fbad348798a3bea62fd6ebd8d8bf43c4688dba9062dd475ec0c46956f741e3254cab46,
  0xc46d82558a2852e4a90b981a7e4de36bf276559f64cd433f4aba98aad947da7e365d446cc16895b3d3f546a58cb9c2f4ad8189ab15752a6aa8b7a0243d5d555,
  0x9ea946189d4f5630910e2c67b159ac6c17aef8189da66ff8393550d6d16e87a773d26a5b9358a8ab7e9076293d1d572bd13341e7a5e86097a4aa7dfa5aa96364,
  0x21cb78a8d32ed0156d15186779762ed537ea2a81cf42a4bbbaaaa7e9a68a88b3ee7a5aa8c61a1e2ecc380ba4a68e9304a17ebdd4a5d5074f456c55622ab4921c,
  0x2b4bb30c9da670727a1ea9bab5077d9372fe0743146a19012f95b4cca30f7094056e345013a41a3493169a7b30586
           ]) (by decide +kernel))
          )
          (br 141
           (br 154
            (chk 8 5 3 3 5 17 (p512 [
  0x27ea322da5aba4f7415195e8f71fa5e90b50ba4fba38a5414bf4253d28e7ba171943cfb618bd2933d1a256eb29ebec7ea7aef1f6c5738f717121d5a7ee2ddb37,
  0xad7da0b3d8aa844457a8c9f6738eb1ce3dcb142a96ef414fb5288cbacc3608ef2868cc2cc359c3c8287395d3320a73c248290573bae32adcfc5b475a2aad2756,
  0x7f0ad7f9cea520a76bac8c9a25262a329157598a75a394b1d64efb1770c1469fb4382a12216b3305de09a9ec15f63b4e7306321fe699cf494645d972ed1ff7d0,
  0x738a49dae740e8e3b57f7bc645cafa5253d2fe8e3f482b047e97b477485ec2ced17a76ad451956e71fa4454aada2aff7785fc4475c64ef7bd0c0cf3d8aaaa31c,
  0x305153dc598e77ea2b5749c4157d7f96349c5c62aff779db3d1da85903414629729f3bc849d6a322abf20ac1
            ]) (by decide +kernel))
            (br 156
             (chk 8 3 2 2 4 15 (p512 [
  0x2aaafb29eff2c28cc1d6d9fbb4a58f754d4b55a1618b5cbfcf78285cc14d152e7e3fd4b0b780c14b58394f58d3356d4b20b530be404edbeb0df63dcef3ee6f4d,
  0x151929680962bdbec544c9013a60e8ca6f052c21f60a4145b8ad479df19b294bbeada13e51c64c99d628d16fb26e8cccef62e42e60a889df55a98b962c8cafab,
  0x11110e9ba0e73d64e92c473a16c32169ba7f6d075c46028c962bd2ca88bfc8ca025890144485b
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 19 (p512 [
  0xca2a1ef194551eeb769371ef192a6c13ad1550ce9889552c4e92329bc4483a1277a32454fd519932a53a424eb3ee6ee71ce74b0c7fa0e3be127ea228cbb67f33,
  0x7a7797f1915a20f3d2c4bf5e8ef3fd651f67fdec4faf74952c55ce5a443e0ee742c5260e80c567658c1f6b1566aaa1a331513e7f9fa2ee1287c1c83a135316f8,
  0x55e325fcfdcf372f63ba1ea39152dd0134e0e61c4269b753dce94f6ca60887212d32ac2fe2b7121353ab9fa22aef404e917b193de161762756e519a70710f9e9,
  0xe2dda20aa1dbc6195262c54b7a4e49e2a7ea942f4c58abbca49d6206ad3f67b190276a52f69262cf50b8a9fa88ab282b045e982889fa75afc3f49b82959425de,
  0x8a6c4505082a7b013bd6e4f5695357ab30b74662282b0411950ede30d260aeb14da4a2285c54aaa0a9ea2ab19d919564ac9f6829658c8fb9e93d254b13ed912b,
  0x9858991034ca1e464232cd0f88b0cc5bb8eb264a49fa7b9667596f6f3265b4fdc7a2a456d30b0fd7bc4460d054554942c82a22c111585986b3b78fd4f6d303a3,
  0xecb705ec360882bedd64648ca74ef9fb9c93a323de223ad195b93e1ee74c44ac9d3051de749bc7486526e0aeb20ac11eeaca027499924ee940e0aa5454a4a2b1,
  0xa2b0140f5abd3f54d8285fafa7ec0622b729a828bf416067da16c329abd860e154d4cae283cf477aaa54e0e467161df3b54e86277075ee7aed0d37782dbed2a3,
  0x9d9050729d53115808eb53c448a89dc16030b05caf54d8288aaab0585ac4759ee85a0a7daac80883d548394e4c8b8966b1
             ]) (by decide +kernel))
            )
           )
           (br 147
            (br 97
             (chk 7 3 2 2 3 12 (p512 [
  0x42ecf79fa2b192926898a39c739ed35294ed9fbec295a25ca86739f27ea7208382a2299d8cb34de32c121660a327ba224154f4e5612e50950d3da69034de7ee9,
  0x115206829eebd2342ce165fa7a5da2ab73f
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 21 (p512 [
  0x342ceb9b9192fcc142df61f640cfd3063240e223ad033f4c14466f059c89d977193ec9e8bb82a1e20b19446022b5f6eb18d3b5d6415f79342484a6e88be686e7,
  0xa684c1c42e0f57a48ad24d471067b89daa6b7839f6a3baca39f733a1850e8efb34d39445de3bd192dc8c977079ebb47e903404fd0bd82a7ac18c8b155cfd778d,
  0xbb859d620a87bf5157d9722fcb757cafaa79109d3ecbb83ae4a99f6a5a9c576a6a3bde322ec9c9065c8b983bec859fb4ba78eb1557ebee6e46442d8e18f3b8ca,
  0x1fb353de92f91d683ac29b93260915588167199d977030e9536beeb1434edd7075b9853dcfb3ae8e43cfd55875a969990341ed6b71827ea0f3b1f68ad1df33d0,
  0xafba78fd535114147baca5ba0b4f838bf0994a94f4f41d5a274fb2027ed1c809fa446769f1d6809f6ab20283a66a9ade862a70728f431822de9a535f7153f501,
  0x9a16bd4158e0832fc8d80bacf71eeef42d5616b0b2ac589039d95677b4e6f1117a749f63066ea48fb17675c467e4dcc18acd44d622305ea42df642cb716ef518,
  0x3b7d9d6bd182a68bb4ed47265d6b71327daae87052664568e41e1658d4d42c3a4ef49ac49f17a698fa5f962b721651d0b5d90b2f505698a6add0b75a3ea60bb9,
  0x59d3bb29d2aeae57a41ceb52d032aa4e54f465075ea9ab920e166b1a77558091953a756e0b1a6a030b03facd6eeb216fb9b919097295f6fd558c141c9f1064f9,
  0xb13d4ae8d30b35bbd4fba6c248396e041aab4d2f4ad7dc1d3714d7ab05622e4f53052b1510b244b0aaa87a760e3a50b2168790b7488fb2a2aaec047da02a731a,
  0x3f4bd3dc
             ]) (by decide +kernel))
            )
            (chk 9 3 2 2 4 18 (p512 [
  0xb2f662c8b7e841c148b9c85fbae8650cc185b9c4d5654dac669a66858b1a729b1830b20660ccedb1105e8ca5cabec117f4320b6181a1e42dda888e77ecee6f19,
  0xb3910f9e90542d864150b5eb049997d43c60ccd435e9d656a17110a7618bd99a16e99a8fd3dc27ef675c148294f5e842c253953d6d5b846a0aeb30dd22f55b0,
  0x10c409733d52b05ce43d031cf1542c43e067b9eac120676cfd863dcab136c12c23de7e3dce77595f60d742aedab1d949f98283b1e223b50f42c5e9033b5467ba,
  0x6a383a167783ed95ef3920e52465b194a1d4f775d0dda2ed3d2a64e9729d8c8a2d7a5d85e94a87d4c9dae67a1dafb4ed470720e8a977390a3b7a1e17b075fd0c,
  0xf077f8d3315ce3bcb74ecbb30cb9608f93066b3d107306daa5a2a2c75d5557a2f4bb21631c623284fc2d77c18b6c2c9f5e8b6bec5caee8e1045d2d4b99dc1c17,
  0xf8bf52e928b32f3f7f876d345352b0b2f58e2dca4bfc76a9b0b5cc1c8394da4a963fcf53ed561f77f29c83d24aca0f5b639392b676c1d015cceca18529deb713,
  0xdaab2f6873929a3bc859f34d2f6920caff1fec1d1cbd17aa6c3cbfa18a6c2d6339cff2fe6ec10bf7fab25d9ce75a0643e871117e344a17690ba696b9f851aaa5,
  0x10f404bf21e809565f85ec2cff2c2bcaaa81bec558a52c69af556d0c7f8e73fdf67a856a07679b8ffad87d9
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
private theorem c0_sub_10 : ClosedState 218 (0x2000000000000000000200000041800000000000000000000000000, 0x1008200000003e020000000000000000000000000) :=
  (br 154
   (br 89
    (br 135
     (chk 8 5 3 3 4 15 (p512 [
  0x5162a494a67a86163f484c9531216f58e8f75bc95d4d0b8296f42c485da8e9428297e89216bcd94b59dd2c30dea8c9da172fd2b65288858da4eb277314463aa9,
  0x3e7ab0ea662cbea5a609a2778ed30c99aa921466f3532aac5cdc5599f63bb8ed3f4f54c4769a267a16776f17e5a8c30de63d4dda19f6f5dc346debbcdc7b9dab,
  0x3731f431bcbf619cc589eea6aaa3dd194166e33d4da18bfd65213dc27b094659eed232759823bc68a64fd39ca4426d2609d633ceb55c748fc145fd4368a7a3b6,
  0x14e4d9ec992c4589a682c2c7b8bd858d258a1c2c616c70bd33e1653a22828a12128c995daab1127aa0a26d7ec30fd2e912b91438585399f875fc67ddea64ad
     ]) (by decide +kernel))
     (chk 9 3 2 1 4 19 (p512 [
  0xe9fa7b90a55cdc7b96a698f776a84558de8920669a6ebf182525fa8acb63a4dc5aa0a96a4e69ba45aaaa82c7c8f91f7ba06bf0f79b9a7310a72d57a96c66229f,
  0x94650a51c55da2649fa6eab34c345a71f1562896b1910b9ba8e51e322db0b8f9bcbc9a22f6328fcec33e067e9da7b93d8ca860a51ca3bdd3b40d7e1ea76b4c4,
  0xf713a4490e45c0d7ec3242588b126e8cc95560e469a5ab15091917ad32861221290a64a55a885274b52946f6192523290a141da86ad2323bd43090d398a5afd1,
  0x606cf2ac40d9e55c450ebf0cf47cc19ba4e33c609bc2663e67cdd4b5a874a32f7113271117ba27375589bc0ced52c7e98eab9f92508b17e2247e0a3f51126e3a,
  0xe162c4bd49c85c7e76464e944d561567b1a4a9cecb119e58c0ca3a76eb9fc1450a125aa062c4a3aa6f714713948899ec574ee2224af740e3a1d70533cf755859,
  0xf2f4ed96c748582dbdd0940c42dd2bd5a853af495a263f4f79bb3c84cfd562f4ad0b577aacd38cc44689622c60628d6a40cf728ce950876c7cf749c5ea3e8ccd,
  0x9a625aed5d63e3a4588bd31ced55bbd1f22a8ca122c4f755b3e6e1da7bc84d1132c15ac2c3b4f7678fd42da633c1fd630b44c689dafd19ed1bdc67af66e1a2c,
  0xace9485153f50912db78b69b851c653784a2a7e957232969fa131c7a8f133f6a623233c4d153f6cacf1fa67a8e75cfd564a676ed0253ad2d77a4e3bc76c64b15,
  0xa52
     ]) (by decide +kernel))
    )
    (br 80
     (br 130
      (chk 8 3 1 1 4 15 (p512 [
  0x1398b518efb388e72eca5306069b162968cf3dc8919f4d19f2d4694d7ea8c5282fa26ab2c444c2576768ed5a98299146588e754c4091a891473f2c57e639729d,
  0xd260e3e2656ca711aad9cf4939aecad9721cd227b9136391539d1710ab913eb5226c7459392248f3f5495dbec8fab64553703ba4a6e63a188abed3756cbb2d4c,
  0x52b04b919ebf28674a7c7e8fda488a9d2a69cc45c4d7e134a744cb95891363aac29509a48da33ca55a8e9466723a4c11
      ]) (by decide +kernel))
      (br 82
       (chk 7 4 2 1 3 13 (p512 [
  0xe7ba1674bf47a853bfcfd29703a48ff3a4f59c8bc9a2ff9890373889976a59a696bfd0b908b12d4c17bc747f93139cfd42d0e3fcd342cfb908a75890b2c57717,
  0xb11725d8fb345a7153dce91825d9f62e4bb8cb9cb69ce3462aa69eb0b1627b899c55ff2d07dab626998ad6994752d555365a3bcf7858fb73c8426cb931d0
       ]) (by decide +kernel))
       (chk 9 4 3 2 4 19 (p512 [
  0x740d9e2c41ef4329a06cf16267d6e16176cf1048916290c25da40c2ee12ed362b78fb849d29cbfc9ba1e7d9a63b4cf2c4ea4788f5dc5e7e56495a4b1d40d8299,
  0x86ad18e21cab9ebfc558d37f99f171ff2d0ff559a71d26639a06698ef8ac2d6221c45ae5213dcd133dda9f1a628e9a588b54250f090bfe5a84a6e87c744edff1,
  0xab3fced90863aadee2ec9b14329a06cf1df1558c2c7d84a13645afcc1739d240d9e0ab33d7e7b9d26d1193a4cf5f9ee8d172fd408d34b440d7ee70eacf8e88f2,
  0x5f8bb204679fe7695aab90867a5aff748ab28c7487fd0d4d989cc679a65dad44adfe81ce5622d4989ce9c9db150c52fdce76a24c143c5c4548931d56678ff748,
  0xc3fe5a8aa6e849de87a06cf242ed19e689da9b8d352d6b346ea09acf92cc56244ced1dafd3d452d9f039dc7456e3a5d4c5469259c8cf4c4f5848cf3d456d1b31,
  0x4a62bb90bb47e88494f4b43d2d17228c8f7f8bf7eb9d5628d2d5e53316a99bdc5ac2484977031ee819595d93360a359e146bb3f4f723509146b9768ef16a87cf,
  0x633f48410ebf3451a58a43717d871304399128adf4848da3da74ea26284afcc1205fae7262588aca2644cdb315d99e5a83aaacb533c2accf44cae99aee122c48,
  0xe9408b12865caad4621467a8d213a4ea2ac3b98eb11f68143c24539a2408b1908cf2d5252c6062d4bb1625d91b0308d2c5deab8493114746903154951911a5d9,
  0x3f422674b44a77ea5a8d0a314656cfe4274a5ab11564088298b3c679332893d5242fa725cccca73456223503151761deb12e55631a9a0e65fa42853f4
       ]) (by decide +kernel))
      )
     )
     (br 130
      (chk 9 3 2 2 4 17 (p512 [
  0xb8b92f4a3190a2173153abec7b87d944b18aa9b3714a5c8756193b538e95ac7d3e296818eb8c90352d814667a9129a75ac53a0892958658976d11a2e93ad3349,
  0x95463442167aa68c748976a51c48caf54e0eae909b29e3e344b9a38b93466e47e1e7328f3911af7588a69d2d12f4235a25c8eb74db444cf56a42d033fc345ce7,
  0xda25281ba5094c93710224582307026d8c8d322c879164eb0c9f5ccf408f44b0cab3a54a1f684ae4d111e156c3449d2a526d223883aa1291344e70fb448c748a,
  0x529ee30555948bb1752d908c32f4b509f5ebac1d51a7ecfcaaa95d2990b54a5a21a65aab761345d21a65a936e94f8ac8a50eb9d916a74dec22d57d16a8bb8ba4,
  0x8bea9484a7c19e44a2d4e455564894a1d28b4ed3e6d5e8bb2d4ed22260ae258511244c1296da769b51a1729f98652c848106548a3ca34ec64328c165460db5fe,
  0x896a2e54f1f1372b1fabe97ab8d0dd2214fd10a769fa32b44529615e86ae920dd42d53623450d3644cec46a2d4e4445a8815fd0c61cdd3e6d1562056a5190a36,
  0x58ed3f48b688fd74a9c969a65863e4ddf69f1fa4e509486aa9d1fa9692b47d2d74a6c4aeda585da8f8baa693a7e8536228d3b4879da8f3f5a25dc5a97b474fc6,
  0x8b1a2c718290a761fa9d97ec24
      ]) (by decide +kernel))
      (br 95
       (br 139
        (chk 7 2 1 1 3 15 (p512 [
  0xe33e07431d27aa2b3328e9ba662e4e9438fed3162474b1235522348f55aec39eb2ad90918667df492ad50245492b9e5251d4d56e223d4fb1ce7dcc462cdd1aa3,
  0x455473ec496969bc0c60d4b9fac6a387ddb65652d6351d31929039bb0c55892a62fb3fd875b0cf56ce643cfb458c32ad1e3ed6a242fb39d3
        ]) (by decide +kernel))
        (br 142
         (chk 8 4 2 1 4 14 (p512 [
  0x34ec9293728d6a3451acf0b16187eb451aab9888552e429d1fe495333d484a66618f6d239c5ecc4d31ec815a86193a629ce69cc4f5468fd3d66e4dc7fbd65a9f,
  0xaccf2164aa316a16abd1525ab0cb13a9533dce74b52b6789fb0ccf878e79d92b30cf59b895935560d25890260da4b592a6c679d621562163252f5718482f912c,
  0x212369633c7fa3c7aa361e44d433d4899868f2128d9b8bd2e5212c4c722aa996aac1525adc58616a892145a93760a359e1fe7e9eac334461b14b955881b3e762,
  0x3f50320669bfc7f9fae71116788d98a2ac31fa90a123d5
         ]) (by decide +kernel))
         (chk 9 3 2 2 4 17 (p512 [
  0xb618a3c4d1f226fd464e91ceeb29af7998c310974a628f9864c51940cbf6d4f856b9c62d5473aaafd2faeb4b489bdeb628ea6a62c32d44f9a2fd39c9dc0e6f11,
  0x7299bf4688b1235f6bea3f151ee74cb47a983211313ed17097fa7cc491333cb17f9ce0bd899eea6cc56a39d7d43e1226c28efb132ea43d7a96db418a5fb6a268,
  0xe703ee9361488fb4ec8b988c5898b560a341d5865599e486268151bfc51df65e9d649d3f40e2a4cd03172389cc8d26343848fb908ab22c56a35fa234fb1a25e9,
  0xc3c5495b4711a629d51e4ccd10712351655c2421cbef517d42c853a224548ec2ed0f67921214fd449c41c51252d9f5b1f68fc545aa92559ec5ab053618691274,
  0x240cfb28f4f3111ac17eb9c1f6e7459312247dc54f51f67a9fa5aa1d521d45e97d4b4e948aa48131474a625e95a0d7314cc6d7aa2a84a35562627aa2c7ba9654,
  0x913a4d8ad45c250a2ac9b3ac5ea2c4de06a39f7192067da8f154788b6088d1169288d9fbec6794b2e5259f93b9bc0d4628c5dbecc1908beaaa3a91a911722351,
  0x2b47e9d23f513ac93b98bdc9f9134ee32aac0c68a8e7e95b091477d8a5a4e81a449d8485f4ee2a40d3b3449fa624dd3f819d71
         ]) (by decide +kernel))
        )
       )
       (br 150
        (chk 9 3 1 1 3 18 (p512 [
  0xf089ab6ee62a9aff3b5193d48bbed7721115a48fd6898295851bb476a3aff1fefd898c15347ea26d1a58ff3b51d588ff74869464c111347dfea31fe7da7e42b9,
  0x4885b44b51fe7dc543be175ba48ff3f4b5608689830b3b6334b1865e913464899de9bddd9e2aeb63fc77a6ecf53455d6ce633c67bfcf53ec89a175b1f74da591,
  0x88b3ced3d6324ecfd3a5a6739373ddf6a31fa18e61aac44aa4b1294b56889b31cd12c55a3458a22d0f1525dac5ea39d0b3d5835915b7a8a39eed19c88eb3d157,
  0x4edfe9391d3f4b534dd27aaec13556265862ae669b91916e86465f61565aa3af73d5173fdd29f1fe749da39976344b1454888ef430ad316de68c4c54a2b37558,
  0x58aab0c367ab62ad1626cc35a8ab15661a44e616ac31ea62aacfb54858aacfb9c8a4d4cc393bdc8c8c31a2488b13a95acf455562f5d616ac32ad3669ba418b53,
  0x8f3fcfd1f63fe7293b1c7e8fb3f4b556a3234
        ]) (by decide +kernel))
        (br 135
         (chk 9 4 2 2 4 18 (p512 [
  0x3bacc3224cf1ea699f7690cf61bf467a654e10e89bacd35688b34c7b87b94d2b2c66669a863fce789aad1e21cb11f67b94385bac4450b9ba9442a227ea2536a9,
  0x863dd65ac88b5ab0d36234b516a99121779ea9ba5650e6267aacfb1de6196a33cc39ba9c2f5ee5a89d344b558a6ce74b0a55c912314fd21485ae489a22895587,
  0x30c759eb433bd57214ddbc738ff1fea54fc5ab3d4389811a2c4491e22c8f469cf430ed4ac8f469fab2d6445ad49096b17618ff15945d86a73ddf63dc278e742e,
  0xcf4306f561956b126230dfb13216f7478bd314b5304a1ac6398c3559435abdc30deeba99e988b5344cf4c4e6b12ee398d1928c17a91d39e6359262399ce42953,
  0x13d4b958d0d562a68bb448999748511345ee76a2498b14304fdaa96ab926244853a1556f5618b927a4dd3389aac3b5d6448b97e9eaa7699733d44dd8b619d655,
  0x1a6f4d33eb22f42f4c5c3aef4d232cf15661ae6a6730733bd43a9b068b9ee7a8bfd4d834cc2964299a6e4c9fa3fced33d0b1312268a62534a533d313d64216ad,
  0xdd62484b131cd37a8eb22690974f72258aab0ab2349e50cd33ddd621cf7aca6c2f54e58829528e745d0b55ae4678b9d0c7bcde9ab28b9ac6b121eaa50c50d17b,
  0x11a533ecd304cd0ccf1a27ad648745d4e45b0c618fb458ad43b1c21c8b5394a7b96558a3c3dca7445211eea54493229d0b21cf7226439eec733d5a3
         ]) (by decide +kernel))
         (br 155
          (chk 8 3 2 2 4 20 (p512 [
  0xb8598b8b91739e4a2133f48490c5df6495033ed212931d7a9613153d14a26e2253a26ab3edee4450b27e6728e85bdc46bd6324248d3171911384a168ca3ddac3,
  0xd2126991d2073b495725c51747582a31ce1d5252d5463b6262774b4f4ab7e82b55668c44ed234fd7b911424bd3063227cab1fa7b9ce16cf13d848a3ba4c58889,
  0x58c2ce7a1a271d232738e740ca73f5a6286b1484fd226f7558559a2b1484e74dc447da328488b27eab898ad296fb266c644c89a3b3146485bde864656f3de42e,
  0xa761ad3f0313e479cd1630456a7a60a1dfae72965e962162aba18d339cb181c2c5890e40c81a1d0a17ab121d1e7e85abdc1ef195e98b0385a6c1deeb849fa0ab,
  0x13efb0ef39aaceb13e63b4c339d611336a3d494fc4fdd6a71a69f8493b27e0629c44d1e46
          ]) (by decide +kernel))
          (br 140
           (chk 8 4 2 1 4 14 (p512 [
  0x9a388584a761d65dcf44f6aaa3a8c51a7244a7703155429894c56950d475567b097387dcc4eb949eb3f16a739130c1beb0d1a5cc77aacd327ea3a167bad57b11,
  0xec51c55da22b0b22a7b9f74361a7c9e8a3a3a162ae8fdb452ca56a44d0b0b6f708b7ba8f4b46830e1656bdd562a54b768e716a818eda3dbceb84b3cb593da98a,
  0xab22a4950b425ce216ab39d7b571828a98610e94a133d42c899f7477393d3dd0b4554776a3c14a60a6cbb85a2b1f1828a884cf52142c7dd1d1f73842572eb3
           ]) (by decide +kernel))
           (br 125
            (chk 8 3 2 1 4 14 (p512 [
  0xa8ff89b4452e12b0a2ab93147fbd4ea42484a7c7ace4b592cfc99b362ed392b65ad2e2e7b9651fe94acb390ea619adaa8992b56abb2b67f9da5651773d2e7f21,
  0xa9d65a8469465ad0e6216295c55259cc5c898ab73a2e7b8b107355b9dde22ed31ad0330cf74fc9c3d55598a525a8f5297091d68a9fae745c68ce6fa294a92d48,
  0x54c2624fa5aa6a94259b18e14b98c5626454f54253151d0c459da11b153d5091725aa8c8aa522a70ea59d5fe928fd1faa53b458549b4c56ff471598
            ]) (by decide +kernel))
            (br 165
             (chk 8 4 3 2 5 18 (p512 [
  0x28ff4eaf36914e76a35a60874a5cf0309b28cbb2268b4eede2ae8b5345f2b68654bfc3aa7690a5277a4a8495a76cfd275acc490854bfd0b61bd424b318e9d2f7,
  0xfe92a06b59e881a12a32ec5597640cfd92b9e873f0fd288fd3b509aa8a32a476cec5f4696f49ce617753ab6ff49f4e1fa53a077311b4356d3e4fd03424ff2769,
  0xff55d25475a22931d60830ca331626abdbd1715b1b90bab8a37fa26ef1deed9095b534ed42e4eb515b689da485095a8aac0cfd9292912584a52e70589a289df5,
  0x2b5832523a475fe7ecac44dfe77a167eae6b1a8624b095251351d6c46aaa3a4fdb488724f494f62a4ee9a2aeef564a91db3dad8fd2f4ed958ed92b4c3a5621d2,
  0x455970b5d5edf495652745c559766294a5f6d343061a8c61a2ede2129eaab6f252a9a3a4f130b168a7a2c4d1568d1
             ]) (by decide +kernel))
             (chk 9 4 2 1 5 15 (p512 [
  0x522290a923a4a37e9697a8ff39e0640e2a9b9d9614f488a3b3126290952e755498a4a4c51d496d2aa91174c0cc793d564e9428b93a48ba2606fd1557fbd67ed3,
  0xe8f53b460547849eaeb2a676953b4cc64a1a288a2a7a9172d662ff1722e50ebd2522edfa85bb42c62a40d313fd0a7e8b93f54675b9c88962738fd76969535ff5,
  0xa4d54889fa85a0769ab8bad240b5b0d1e2695da4ea21658d3474ad2739693acb199893dbc7faa6b7491094851d39eae5252199a2f3d0a57793d486aa3a6d353b,
  0xa7afd8f93d129819d639976a3c24ed2d29e982acbf64aa32262ecb12169f88b13e4ee6dfe75d550a2f4ef609551dabb2aab1afaff445472117baaad21623f67a,
  0x6c39fa1ca48ff40e7a305163a8a4aaaa9da4aaaa7772768eaaa76a123ad1e26474b944c16b75566ae8b22a7f9db3b989595253d11aaca7b317e93d182ad2e4be,
  0x65dd2b4ed532de76a1275911426ab4745c4c33cbb569721ed1f8987b20699d5c8ac7cc1109aabf67a1fb3d47d8662d73ac9338b899cf5593f4ac9255dc0c7ea0,
  0xb55d3f2aabed4c426f3330fd40a7495a62aca7a1fec3428bb27b7d5648fa533b569095c840cc31859e98c264ab10a19fdfe84833bfd274251e18fb7bfd5629dd,
  0x5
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
   (br 89
    (br 136
     (chk 9 3 1 1 4 17 (p512 [
  0x9dd6ab4f889cc4a6c34e92fe3b3b1a629b3785aa627e9bd5480d35194743467661cc44150baa901a693b989558c9318ee4d0a4b4b13a5291a65a93155c75530f,
  0x4d7e2d4b5ab290a7293bbc3bea73f08b85d3cbf272a3953135593710d43a3e85b4c82a1629d7a6899eab2fd6240c42da2b5b4c988cf9ca4eb520668afc858872,
  0xb9b919c39552073f21cef16ea9a4ea388751cb1baa4251e0a9f6993f3bcad13eb52a4be97a8513254adc7799e8b55ce4698b7a9a1654ccf1374da3f0b5a85bd,
  0x8b12d4ad4f9b47b9de53cef96a529926e80c2c449a31d938e9194b52dc98a8e95dd48512a1227326c7796a5299085aca62969a71d54aac9f90b4d8b68f9033bd,
  0x232958f722cbf9b9de294992c47799e8b1de85a62b714730d0b9b9139f9378c898cde3b9317f2b428ef26f0b1d7014162a19cb727cb10731ecc3488cf17cef4a,
  0x33ad5b404ef5b85aa0669dde6f3f0a7d1cb622d4327c62e87735a89f6992913e98a52d328e98a52b59f9134b469a0b6551e6e28c9f27e3de8f8b2a6a7dd57f19,
  0x72865fa5628f294dcc3476064a52b0a54ca9a8ecdc4ca168ed0d522249f2551d4b64e1dea1ddca1952c318693a7e62b5186a392721aa1c0cfd44e0a40503698d,
  0x1d6bf17ed30f75f8b742cf780a572d0bf9391f69ca4ba91d968b769cc4b4849404da4c92b15d1d5fd0cc0a4e81a262dda630d132daa1a274740d7e3a6173
     ]) (by decide +kernel))
     (br 148
      (chk 8 4 2 2 4 16 (p512 [
  0x6bf6762b45fbf53b54c3c7aa321fb1fa59de53cf71deab24a3fa3eb5a18495fa8c9ea3f60a3d4d3415574f21e2655669d946797ab59d881b4c8f9eab5416730b,
  0xa88cb3cc3414bf4fc465da8ecc5faab119a5a9a4f5fa9f895a629fbf433e9719619811da2c4d148476a4258e04e61de733de973d16e4c8c241692a6cb53fa987,
  0x8ec160677adc9393d4ac8fddc1be4f131daf78293f49c953dd135f85a9daf73a4f5968939ee89c14ed182b58cb0c9fa268ca4e5b84cbacef8483bb3cbf415ee7,
  0x9fa3f6b53cfd3b47b882d1d7e19b19ad6961d3054c52d7e90553d09254b513a5a9327b20aa79394f0914ec14a510e56ad63277b3c4660a4ec849a247d62
      ]) (by decide +kernel))
      (br 142
       (chk 9 3 2 2 5 18 (p512 [
  0x2916b74d9390fd679075bcc5da216559fa5ab3c399530f1d2ef162f54c8b726444aa49b1ef6b51c87c2d861fc9922461afc3a96e1f4d34c9cc5aaac55ae53f2d,
  0x4fa5d247ecc4ed9d9491fc9dcc47119e1fc58b46937d132b516e76a85530f0a514aa3679315e8fd1a2748a550b3c828fd68adc98af5161ecbd2acb11fa51a945,
  0xefa98b73f4a788b53e92525de928efa6c2cc39b9590ef5b9862249b55cdd211da2164b53a19a31093b55953642a5d4e7e294b79894d19e0bfb7d3ccf42885957,
  0x8c12087d688b1415367b9130b2df774f94314f85952f71a290bb4a4c24eb22669a86bfa384169276a630d44c33e26fd29e869df0b9dcdc5b8b734c74a9269c94,
  0x690cee0a26c8569afc424fd2f31367882b3cb70beaae0a4156ea1304bd09da79a24c936b114974a96163bc7bc2c50b3cb57683a60a7696b0b2fd13618c310a3e,
  0x593f4b76826c9f60d2d86b51a231c4fc2d0a5e89cba4f74ac69c4c758f6b1829055aaac749ee3de8e9da0640cf72c5865253f2132748474a129096f4714258a8,
  0xf43fbad6e33c42d27679bc9925675adc5898ea5508d141ce91d284a434b20674b4ca7a769394f41e7a6f172a14fc14518a942c98bdd27a59de495315e9311528,
  0xb71d227e9629f4b3a5219dc2c908ba19e5d242a5a589cd3c58b3ca3a4e4e52b4ee9f4b378996994916260cac83b
       ]) (by decide +kernel))
       (br 157
        (chk 8 3 2 1 4 14 (p512 [
  0x690d90a5b0f44c75a7274a3289cfc35afe0aab24258921172b133d425ea3234cbd5594b484cf5a8fd29ceb40c5394a68ac4858fa83af474a02b50b575aae0a9f,
  0xd6b11332d26e4da972127ea7ce56f0510a4c8d66793f43c9bd95fa21ced0f543d1663d2ce91392169a534eb76c843b50a3b4ef3d9362e50eb116a769debd8588,
  0x4211321cb98cc1c2b6430b5abb43f485379394c8769d27f21a9c9ed625e890a645a94f296a6b28d33b4b585af4379217694eb1438aac651549c86a7a8aa4e7b1,
  0x344b5a6919484d15ba949ca424b4a7a72a134eb2b128e4e5154869e2d64abd13923e87a327b29e87a1e16898fd779132dc7ea6f6542c89a967ecc5591a65dc85,
  0x80a845d43c879a6b725a8aa42
        ]) (by decide +kernel))
        (br 133
         (chk 9 4 3 2 4 18 (p512 [
  0x216e84c1496a72509a69f9b959404264c3829eb3926f155289ca96d35e8c3187050992eaf496a0a68a956a4047bcdca697a809599ba129f53c2f53e67ce55727,
  0xf27b9568096b4d0c15a9a655d1d7a4150d645613dca5ce42ad25285059c9258491543509a4d1c55cd34b47986a135958cdca6947809052dcc325a2650569ac67,
  0x8c88ad254da5a5b053b43a60a76ce6ca30c82986564e937d3c344b976986819055ba7c30cb7a5c7e8e4150120b3920b19292829d315528a4a0b19404e91a7390,
  0xa59054b445bbccf19e77d3d57432b226549a68add64ed589592a6732ca7ad0cacaa65b0f2027b9154b60a768f7416724952d30296c14ed0e9829db39ac8f722a,
  0xcd954752af4689eeb1b68ab52dea2af073dc4fd1c7a9eeb1292778eda58ef5dc84a39473dd3e679df39accb45a9ee595573de5a2da9ca4aaca842954d6793eb5,
  0xed2c874fb4c296da0924589d7a1174b6188b76a4ab51194154a4c899415195b95941562a120a1ead34145ea0b19a78929429f17e8eab23e3dd1f1574724a2429,
  0x1473b51553480983593ac3b69a5e8b13454a3b52a101aac7d3246525206749ea92d3d1f0e60f94f4
         ]) (by decide +kernel))
         (chk 9 6 3 3 4 16 (p512 [
  0x7d1c9ba96618eb55d0c5396a1bd86264f73ad57272a6d3186a68f71ee3dc677da994f3b54316a2997e8e294b51f5429f1072c47ba3986b58939ecc381ade7305,
  0x626190780a136b21e839075252db59094850161d64594cf1bd1f49e06808a1c7c4ae7a869d696d250720f2158d1c24f0341d214dc75cb68e9f5b8cf53ca127ea,
  0x8c9a6559d74726e96a3e83bb45e96a689197b92728cb55c8a72d4d34ea9493956bb90754e5a9b9bc2665a9ba4e52b0c49e7a9baef034f8a12c480a06c311f41d,
  0x56a49d193f4dea5619491a67ec4c51e92f71868c9fb37186768eb8cc8452ca545547a4cb475a263acf74d8d14b5fa991ee809d64253327558939faf73ac5aa0e,
  0x48cbb47ba6ebbd1c5aa941c94eb1a1884ac5530de5a9ec51e06a9a9e4e3f52727a8ca6e93daced14987a4e8c93647d275de066f0922151940eee52d2d49ea63a,
  0x1092ca3dee22e513484f75a8f755c648fa268c8b5243137bcdc5a9ef2d25689b4c688733465a9b8a9cf52b4de320debd212689eca50e248bf483c65363dd623f
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 142
     (br 150
      (br 81
       (chk 8 5 3 3 4 15 (p512 [
  0x598e899d8bf2ad6eb911e34cd13d5363d5052ae865cac47f94d3a8f63fd3233c988cf4c916ff55852d3246bfd055b8fd345da3fd053b47aadc3a96a76d0d62a1,
  0x1cf51fa5c5854555ba4aa731a58d11ce83d64e94daa422d053b6967b98e176ff3f4f616b21345563bc5b1cf374854a1565a8ab169cf772874b17ec74f8314fda,
  0xfe88ab29ca0ab520a26d7e63877bfd1323d5673aec7fa0a485493160e3fd0774830692ff7a88d31468a94ed2daadad6634b17e8898a1fad1314f518af73a6ee4,
  0x31473a6c591114688939d82344f54154b151056098a345561ead116f3152ce453d
       ]) (by decide +kernel))
       (chk 9 4 2 2 6 16 (p512 [
  0x6d0c4151676ae55633c5da172119ee93de661dabb2425fb3d3b20a7f9da2ecc54caae265247ad35211d6329ea9920a99a2eb49fee918e42d0532ada7bce562a1,
  0x346888d55a1e8f05f46afd620f7478e331344295eab10e269956e94daa45ccef5da1e42ce62fd0b698eb3bc85a0ab73fe863f4d176874bbd311d2d319e82a9e7,
  0xab5c83aba4b9216f50f24d58a7c8387f987317b85598638bf462a645ae628f8985ea2268aacd311a68b0dd229b073d50b22644d76698b7618d130e2aadcc6962,
  0x3444d194838f675982f54d96d11a87bd54a2ad72b12967b8f5619d63a60a3ad33739053a5a64c4c53047aa0eb5186895f8b5234993a47ba42ef135562d4e916a,
  0xc35f94b4ca0a3154d1d661b05111ced10d288a929b9ef315a85d9a3311210ed865bbd54a34cf777879242ef559d29b0f53ace9478e90be89a3c47a655630c59,
  0x9c1cef20e75b14f55b92144d114ac1bcc790a22ef559d2990c37a85dae4eb2648d6086144ca4c15a244cd147a221faab2ec60c84469134b26e8f1de61bde62a5,
  0x5934469adcfd222e916a698e93bd135d9375e882ad4c53bda22d45988a3c30c5a485ea0fd6
       ]) (by decide +kernel))
      )
      (br 80
       (br 81
        (chk 7 3 2 2 4 16 (p512 [
  0x53de6e50cb7136a1ad537a594b1d5a6b1133484bf52ce97f9d68296e45e62929ea26289262829fe7b7e9057baac9887f9fab4cc509262b97386996b3142696ed,
  0x5276779077fa2e8294b4dc9da62e71cf09414eab726e828e76098e4e4e9a398a4cce789a345a90344d070b781de4753f5ce20eb733dfe44cb7829ee9910544cf,
  0x38937779363fd527
        ]) (by decide +kernel))
        (chk 9 3 2 2 4 20 (p512 [
  0xb3bcd358887a9644cc5494e49ca3ce90ef3161ef7044c3cd33b662fd19f3714ee71faaca7305559051a65da9c3de4237a6eab1a69b9568f0c555a7673a2d3313,
  0xab4dbfd37588b88727e9e467ac481bdc459ce4f91e7bae54a5a5073f5373dc5b9fa58a0e7bd2ddb310bb4794e34cbb41482b9ccf528bb1165dccc67a9ced468b,
  0xe93bc82cdc4dd9f25589057bce47f8ab739763f66e81855c3d37908ab206e733e961564db3dee2ead139c7eccc73a6f1717e55bdd1a3dd4b14334e9634e1e33c,
  0x20f4ba98e74dc538e274d2c52a1683936bb698769cf379989eb4d053ad0f3be9b21082859073fdce74a6e53d0756d4959475a0e7fd4d03828d350ceb40c29e0a,
  0x4ef3d4ac94a95a7a9dba6860cf34eb2e999867c2c758eba6a7b090cf849fa8596237d264aab10973a0a27f594f5d685873a16ef3d4e95593d3d50714395c14bb,
  0xb26639adcc584905a48ed3fda6264cf3fc5bc147f99e33e4a93c260624ab4a96a69a30909973a9749206739d283c14f55dcf4a59ea3fd2b589d21df2b4eea642,
  0x24e9535a7372967490341d6233dee50d0382cec26e1619ee931612a69cf3309b2ed9e2fdce2dd0216f49534e93dd32769073b4cf10f859da9b58c948285896a9,
  0x55d43595531d2a4a7e8bd647f99ea1aa74d28652606a6d2cd32965f965a19a6e7074c16b2a69a61cf4320ea4b4d4da5c9c779164d873d
        ]) (by decide +kernel))
       )
       (br 155
        (chk 9 4 2 2 5 22 (p512 [
  0xc9ceb73a60a39ca6c256b889ea33c52a2260b9d057e97b223470fe3bd565ab3d057ba8c7ea8e2d4bf315056196b33d0519efd34c7e99f43559312fccf9d9cf13,
  0xb426b23a6cb730e92c616f5559092c4e91cea775873a22fd3d57e1630b39ceb424ed29b254d8a716268aacc382d0c69a868a909112ab29467a128ab9dde6189,
  0xe94790b1de7eb453d3d53e29aa79fd4b9d8849fae73b53645d7f7312726cdeac921738ab1634f749499592b5bc1421f0b7aa12739211d23b54e19d7252d1ed11,
  0xa587bb0cf53acef212d3908b53047945487a16c334d629b1fa0fd55b3d6b45c84b9e6633ce95ad276191534deabf1627485ba9c734c8ab29c859fae74e8859e4,
  0xac5a2ca731c2d5ea9ea7d86f703e9fd3f5b95639ce9478f7314d32163151747a7eab13d84a16b799bac525a2609394c488a622d582c37b90b42437bdcd31ac73,
  0x16e47bb50929ce93d47496262c534f5218790b769cec3132958b18583a4b1859526294e95b0cb77a88f2e5deab1313a5a645bf453e1614e8e16
        ]) (by decide +kernel))
        (br 165
         (br 152
          (chk 7 3 2 2 4 15 (p512 [
  0xfd1ad14971e90b9c619fe234bd478ff2d73db68ff564c32d3294f58a5b53d53d59a181ccd34a54dcaa9effad8ff30d977bad416d215287169a1a839395a9eeed,
  0x6e9a30ea692a76b70c3b7976cbadb6b11a44cc9a9e5bbfd5361a0ed31a35ad25898e6a787fad68b31d86143a7ab6ff33d731cd370f21e187b8ad6c3494e25643,
  0x33cb127cb6b0ec329a56d86c3dbca1d3c55d3f50d9ea7d641735b619a25
          ]) (by decide +kernel))
          (chk 9 3 2 2 5 17 (p512 [
  0xfe262add27ad0e7229d493a453d492fdfe82c1c50d3d83b9c34dff139089f2dcfd2ac839facf20eed27aa4a7ee79d8c130c679eab52acd31fa68b9c83bb64aa3,
  0x4287ba47ec945aa1e92bd47f9ce769fa90c4d57430b17f8d151c7fb1626286ff7482c5fed302fa936d34e0e7aad43fda7131feab17240da260b9cc51655aa0a3,
  0xe92fd762ed074f45253938a1ee9186a74d8c32169ca42a4ad50f7a85361e5d9e47aafcb59296f55ce72ee264151329cbf0f58594e9b818cf3fcb1139b88cf5fa,
  0xea6ff62c844e94e56c5fb05597e8bf22a73a2c4e91a45a9d8a494c534d1e16268a74b496a8b21e6996aa71628f54c4c4594f95a728596a73a1e638fd16a73c1c,
  0x24ad0d58d250721673c95370318625685b0d1630cd3538e73a5074f87fb4d0b55949068a7a74bfd53b6a16c31ea39e0e74b4c1ed8669a9d360733d9a6839074a,
  0xb846c327a8b848e741429e7aa793ed330e7208c34283ad4f25fa2c4c9865c88f4f5524154a4ad2553b44c58b76997e4fac6924e495a1aa7a12a722a529322fd8,
  0xe5294f473a167f8e99c9053a54ad147b4c9e840a3c9b83a5616ed31294267b4d20ecf1258597ec13998f61d4c6884e9533d9285b9fa69cac9ec954e29b3d306a,
  0xb5609632b27e95c9c928f549492db56e5250993881345522658b3d10d829ee73ce42c53a0da62932d12e556292ff41c83ac483c95363b47ec94e94f9055c54e4,
  0xe75364b3f14d7f838b9c
          ]) (by decide +kernel))
         )
         (br 95
          (chk 8 4 2 2 4 14 (p512 [
  0x598e82bf6262a4bd204b11fae79287391eb711c98aa572ab2129094316a8bcc527738d33f54fb490316290c1498a92e71ceb99d8eb39e6645c988c1beb9e4a9f,
  0x28c529238cad0d0e331738b713a5eb9c81304b121ed392a6c9e9534ce567a9213444295258c3d69242e7a48b7224828b263a34a31ce82a2cbe0bc22d0b0f4144,
  0xfd73a8c2dcc3428de55c591fa4ec8d42cc4810eb1173962131444eb42a2c8f16ed387aa41d5fe1a753186850893aed25aaa61e1c53b1477f99e5bcad072770d8,
  0x7349cc340c5be1e93a06758c382a3c408c31868587a068b1715b91ee7131618b98a83a5867e96f294ee0a4355956d2520a9ddb49d93b1de2698a4b430436093a,
  0x1d6
          ]) (by decide +kernel))
          (br 130
           (chk 8 3 1 1 5 14 (p512 [
  0xb7ec4c7585dae4d173a1e53c94a923aca3469777343dd20b673c0cc31a274b044dac45dc865642c14e81b8ce53d4ec7fcad56172e72ac305ce55ce487cee2743,
  0x6f0d41c86a7a4356f7339d8253e421a68b993adc34a78adba54e075733d5895b2e45c8d32acb7b78e975ac693390e95394a176d14c8a74e83fac4d13fd464793,
  0x69c86933f1a2749fb292522ec7f93f33d6e45cad0d689296092714d689d275cad07435633d10713d53936b116aa7c869294cec3893a31cbb7493d435125c8859,
  0xab40cd3534a794fab9d23a6d34920e53e42484c340e56434bb4269a2db4756c339d6b10c34ad6e
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 17 (p512 [
  0xb9cd362345e846b0cd3899eea72dc3a4b2428f71865cc4d5bb4afa4a5023de22ab0ab688d3538cf61ac4619ce3a4b132a6c588e741cb7988b13de5288ad5530f,
  0x434ccc3588cc9ebdc4f4a529cc33c86399e7598a89435563051a4c42aeeb335cdee851a6678d3589d22dd562c4d32af020cf23499344f2b72f4e90fe69ac49e7,
  0x61a74628c5a1a9e3a44d30d534cc9997d125caac69ae6a7a62999ce54cff30e861a72103caf4b1bad0f02a73985291a7914a46a2c74a7ac10b5304a5234f2749,
  0x65a54fb7d6e621db13216c3908535fed291b310f285c84d3bd464edf4fa18e91d34388aac2f8f5468ab478ee34cab5cac50a3ac4499ec30f25896f699161cf6f,
  0xca9a17434783d932792861bc7f3dc7b619a650c7e96e6291ac334f02a724234d4eb916e538c12ddd63d533226d2cc5863a51aa52123a4f727ec32f24ec4c1872,
  0x69faa3cec68a42889079caca346922533d20f59594acd26e74351b9c6184c912c33ac8b5388b1dc5396e6f2c54a26445932a72e4458de89559254cc989c4f542,
  0x3950d497fa8eab8997325292931486e6b49833d21a3bc77a0eb79e98f4f52156662294751a286df48d5a6924c5493064b3f24a7f9fa9cccc83a2347131596067,
  0x639939426662e6a4b445c95bbacc4f22dd8228683d5d3b292ac8eda1ad59120e3467a868abb450da4df6423145293a8f143133792760622dfe4ee8ea71574a5,
  0x8897aa6cad291d228ce958cf49fa0f251727fa17490ab7fa2ec98bd3b64a40c27562b923d6f310b94f57a28d3d5b9db3b17d68a62bc8d14e97d0d1bc93b57526,
  0x88962b744cb697c89a9e58ccc
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 136
      (br 156
       (chk 8 4 2 2 4 15 (p512 [
  0xe908a6df547216a799e77a2dee29aacc9cb99ef0182cdc27f01aa8c1b0cbd14f45892ab7b9952eaa53057d2fabd8290140d134b44f956f7113a3a6f654154719,
  0xe8b749eb210b9322c31e4e9da7f5553ca38d32adfeb71568ba7f4380c1442eb2bda7e8b9132c473a4f3f22e9f53e06435da2ace734d0b13658a176f2d676d95d,
  0x4ad86bcad647e775551e262a70d0d17fd56421ce80c34b7155be96eff155405ff3b51b4cada162a701276a9bfe2630c9b3b48b28ec77bcb423cc12d49b349a93,
  0x22f0d11f3be1628f0d2b606b114785c844c67ea3ab6a1a3ea315340e1b1328e5d52144cb6cc6aaff101c2a2ea390b2ea99cc52b1d639dde81c35624fc
       ]) (by decide +kernel))
       (br 157
        (chk 9 3 2 1 5 18 (p512 [
  0x4b4e622f4bfa62b994ed30a69898b435590d4b53734e42207053a474cc52d8c91719e589c469a3e82a3296c0482cdc58c0c96a6e82a55462fea7a032d466669f,
  0x5869cb45faec52aa4bdc54a9d0c42cb79ba525fc0d36414d326e69a6cad2ad46b10d350c8b2fc85bde6e8faea4dd1f828eb0e99ba1ad39685bcdceb2b25396e7,
  0xa1bad6e3fc7fa9e22e5acb529c4a3482d4c8992aaaa9f3f559554b59ea3040d2abf5d9d621a77a9ead5b8258b643b4d4e34d331fe7bcc53750c4366267953135,
  0xa1cbf69d4c3bd56405370c67fa16ab2ee861314369eab464a9afe662b3374a606344a52528d10f559ff5369a6c869530d346aa6ff52882c04bacc49bb12a9c0c,
  0xb612149f87bcda3626264c51d30b44c6296a7ba1aac29d565d88714e5361e9fa42ab3ac90adcc643e6621c21ddeab89889aacb75f8b78187b1de538a71deab11,
  0x2dd176247b42c47d5989a165faec5ba6685bac89b12859614650e5f87f132436db734dd6e6254ed30ef05f29a24f653886a635710b29d3e660d
        ]) (by decide +kernel))
        (br 155
         (chk 9 3 2 1 5 19 (p512 [
  0xc2185a9629967886a6543182425175fbf486c15ce13e2bafcb50b68e74d466d64352da3b0ca3c15ee2fcc31eea39567eaa50539e2651d17186bf414e746606a3,
  0xdeb13a4264e980a1282b0cc292b3a65b63aa89893f58d65054b4bf25ae9a18bf3dc33e8e93aaea1cb5058c905434ef5bc73a8f551df2d9093150d474fccf89aa,
  0x2d8290d2b28534e429b1ee2d6f74048f6196e436162c4c38b9de45c95a0296a2a98a2ec35cd33a78fd43d4d3be7e21a54bdd2b34c5b6de8aa9eb1cb68e3153f1,
  0x98a3303186a6a62818ad3056a216c31ce77b4c69a1673c0d0e31452ad4a19532d4c5ee30c86ad50f14d1d4bd36a67314b498a1ef7588f734cc1c0d7e13f61d35,
  0xa422c4539fa5b9da58c3cefa687eab30f39cef9f889bf54a4851553485a968ed312b5b8c3295095a9a629c95b0d625f917594a7adaa6b0c2d516bd10e5fa86b7,
  0xced18ab516282aeea3a2e85a1e224a543cb154cb4899ee76a133120ae728e74845b9d6e62c84749ee98c647496e43962828b6d1d314fafc406e25e8872f49996,
  0x16b18a3cc3
         ]) (by decide +kernel))
         (br 159
          (chk 7 3 2 2 3 14 (p512 [
  0x34d1fac08c34069a3f5292034d54c3cba8a396e679cf27aa955989054c61a20b29c794f252c2cc55543c648690d5395a39d8a3fda6554a6c168621ae743ddf21,
  0x4cacbac7c30ced2c5932f8b12fcea15ab12b6bf5b9173fc77b9c73afc739fea9e4c7e9d4555a6b7439835a575c7cc47f8ef3f54e1fe869d72b47e0a33d055fa0,
  0x17ae9169416c27
          ]) (by decide +kernel))
          (chk 9 3 2 2 4 18 (p512 [
  0x7a174f2c6b08714c4a7b2a57438c855a174d2ea858ff5595956d1fa68e9a19a76f2b212d5596a6995b313169aa98c3a788517ec334d1f15661a169b44aa61f33,
  0x712ba6851d43485fe758cf295317ba26ab0a99774f50d2b28667ba52144dfe7585e9568933deebf202a3b4e5a1fb2d11342e5a4b5fb43738f73a5634a42ad526,
  0x7baad0304caae5a829d69e1035fe4c1daf798a572d25686c169a39d171fa2d97e8bb0ca99ceeb17f4d1172da9aabbe92d3ad0b50d3128e82c0434cab82a9d6f2,
  0x5952d1597eb15ce17eff1ff6b16e61d6d5369cc458a568ca525554e44ceb2f834d63adcb4ea16cbf39cc192d414ea4794e8baec4acef45cb6ab19e5393ec3a18,
  0xd6a2068b18a74851aadde30ca318aa97bcb42f60633dde5d56553c644b57e8cadc5b8bd9fb6f112a961ae70fa78bb2aca6c3c55c65172267b917879658cb1686,
  0x855a15b4d3a4cf4c8ff62a2b2b558c6d5565165b7aaf8b16ec52267b8bba995262cb52b8cd0c55d2b7f84aeaec387aa617ebb18a46aa65a3fc61c3c4b6b687af,
  0x77050ff96ba6561cf2145d1f16261cacb4a564ad139695c5665690a5a4a626c55f867d54bf414e9202899135da2a26cb1226bb2a5324558a54d2174cb45d9594,
  0x875952d60853e5685b03551532d52c64aa97d74a262a61cdde89d5565315ce2def729e53e1f5315290a1eef39c548b7131d682a1ee9968b1162e74b52114d819,
  0x53a267495a2075539d8a2b5fb290bbadaaa314c33f4d3958bb9cd5529ec4ae31556c7b98a4ca16a980cb4828d330ccf95a9e4a63e41602b7081a2cb7aaa5a5e4,
  0x156d330c84a0b2123e
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 157
       (br 148
        (chk 9 3 2 2 3 17 (p512 [
  0x33dddb310b7458699049b2fd8e9f8755251582853add4334d3f7a875759397b8d32eca94b4ab2cae73ddfa33ce73f4a3a7f1914aa4a7f0527e7ba0a7fafe06a3,
  0x4b734c60a7e92a1d7e3f4ff41468c544656a92b04689de8ca9537030fd73874bfe9e3d56a16ae75ad4f33e7a0d37fc553d17ef5b28fd43dee52c69dfa6d4cd1,
  0x2d5888ca26ab34d39638bb2ac235b90f4644322a7f99eab2ec7ab4ced4d88b3d4f75fccc6085b528ef3f59e62d435b9134149c96ae75d8a71feabc4da622ce93,
  0x26c8b60d7653905758e73acc6898cf1fe93ce5651174f558b8a35650c182d4cc75fd0c6992119e8a8d69fd3c8ac4d561bc679fee925b21117135d9250a777df5,
  0xcfca9afa8aa0a4665a414f53de7ad120a4553f27f056999f6b1ee1ded37391920a7ed8555a99533ae7aed1fe82882d967e8aa174f0fd69a272521e8fd8c2d9ce,
  0xcf304eb34c3fcc78f292a9
        ]) (by decide +kernel))
        (br 130
         (chk 8 4 2 2 4 15 (p512 [
  0x31d660979a4aaa9f869535ad0317cb516a9fa7e3214a8ac2c8cc0e9e838d3464b793ea790d69a33792067396cf7519154fd198983fd4f2d9eebd232ed4b68739,
  0x6cb49d6b12add32d1761371f524a723ebb176b73ada639ca7a3eb7202d314d5b9d669d25463ae6e3ae324b45597651d34eb466872107d14f5569875a92d35550,
  0x924c9494645b3de7aa30e9232c11829b5360653519a18a69eea5ac7493054650d0f2fdd73714ec5a0e7688ab4d039ea9b270d38aa4e53d69a9a1a435075b89f2,
  0x406da2aaa7d267e21a8ad269ad31624fd4d5aad6525154f54d53aec739daa691939cb1434bca9a7ba9c8cad6
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 17 (p512 [
  0xb9314950d5894e0df734a91f4353622e63c2cff43b4d0724a5651faa8872adce42e333325a4aa434322ebda66a996d2a49546a864c4b94b54341dfea33de72ed,
  0xbb459563fcbb31d0d363f5132c5255642ecb92dd437396b071fa83ccca5c342c2badb51346973a1953176cf2f663cfd6553dfb1912a898e753c84f7518ff1765,
  0xf7988b716a5b93344ccf428ffa5a86ab0ff42d56d326234e96968ef5b8d339e1a8c94b85aee42177314844c84a9cf317e93186a2ad311955890bfda687ccc198,
  0x21eaa968bd34c67aec9fc1e265a45dc1cb8acaa9e04d120f0d9e8b70b731d0aa5bf489c345b8c72ddfa86b4d073aca59435cd1352e0e698b77f9fabb0c77e9d6,
  0x82f73144d3f52667657f90f455ea4550f4e52d584d326e1ce8aa6e9b819154b66669d6492af6162670b25af72f456bfc44c9893f3d7fd9442ddeeb296f590ac4,
  0x9ee6d31372fc6345d0d33558b54dc969a6ff12196a6e698ab262e734cb7aca95471727298a6e4c53d779d626ea7b28496b2b29a3038a85d9a674c0ceb19eef8b,
  0x857ae71ce319392fc2fd7b37272e7818b71e5212fcb99d2a529c4c54a636994b34c9689e9fae720e8598f2daca96a525a4c501486b2a5af57617a378bd4f8592,
  0xbb8194f2734d14c27e0275c84e914b596985dc842f4a6d315690c648cc3e670b266969038aa4228e9fc0c4e5317fa3241d2d7eccc992d433cc17ea0f250c196c,
  0x96e8744ca591369aec596629c9d25296eab8090350cb89315c57e9eccca78a887b4d131773390af49c9ee90aca25b21a6937ac84393eb52842f4a55a8b58ca6c,
  0x4846896a7ea42d320290a972d1a654ae6a1c3c9e8b543e427e9013dd2196a6454d4d9889f10a5f
         ]) (by decide +kernel))
        )
       )
       (br 148
        (br 82
         (chk 9 4 2 2 4 21 (p512 [
  0x26c6c796c899229d12246a1e0a53c2f90533d165bcf5151ef2da3c64344a4ad54f7a9de87a0a3fd4f698c32c65ad0c90ce4878f8f72932d50c819ee82ae6330b,
  0x4c68a66b710f1716eed698a1bfced5a8c334c61b3e1f3129643d86a18a72acad21cb7a796a3dd0329289a062de3c2d5a274a744d8f746a065aa1d9e2e49ea925,
  0xf51ea69bfd6a4e4b534e07171fe678b73bd17186fd9e8fd9985c67a48bf513a58c32e4d154c3c28dda3d4ed183a51fe76a347fa2eaba1846c5e4e4f5fa15a7ee,
  0x94eff0f54552b414e97f8ef7dd3c5699e7fa0af7488ef34c699de7b30c7799f1350c7dc1642ab1ea14b61d3c6324f391865891aa37d84f5df4f29f2b3a5a6344,
  0xca3172d32642d972908fac321c81ade0a28d9e4cddab50ed2d5055c9057491a7a8433a49926c4ca54f5b887fbec82cace90ff7dce4b7a4eb512a74bd5a225ac0,
  0x53b51a286d13fd3d0eab9243132727bc7c90bd65a20a8f29e4ec30f523cb97f94f40c68a9f2b3ae0a77adc4ea4253cf77e9a22356e2ee4ecf09929dea5c9d226,
  0xa4ed265a63d50534d1aa31464158253d4b17256936d34164218efb58cb48f9472edf6274bd9c80db29054f44f5f6f7595fa3b47b93b05a18f51ea68b4c8b1fb0,
  0xc1174bb53c999bc26e8705172568331ed3647b4c26d7626da6b122631e86829fa15abb69a343ec7a819762c4ad2
         ]) (by decide +kernel))
         (br 152
          (chk 8 3 2 2 4 17 (p512 [
  0xfb4929c79469629ebfd8653ca7c3d538badc9f961566968987ea553f21253d617ed2d13368b8c4cfd556663f43f4db4ba68b72d44ad84fd9e830ea6fb465eeed,
  0x1aa65d8e72d6063fda640c93a929fa8699b9c7aa0684d957e40c81afcff5650e2d51933e7a2ecd339c81c54eb17ef5588d12c43a962ff172e74f5464f4a693a1,
  0x86ff0ba1757a7b8b539e8677a324552555481b9cb517b0fa48fd5348cc3c8c95a3be4abdd08adbf54346666cf17a4554d7f8c3939de3be1e22aff2f5a673c5cb,
  0x43c81a92d33bca6949699de3f552ab3151a31446bf4ef3a4c1454a6a2d7a1b45ec54bf2a4f5588b4dbca94545caf49ea9a5e94e5bd4d53d7e4f4bd5ad2c9eb9e,
  0xad2d246a7afd14d7e8c8ad2fd534b55585693b75
          ]) (by decide +kernel))
          (br 159
           (chk 8 3 1 1 5 20 (p512 [
  0xad3d9560559306655ff433ae93051055a5216897211b618aa4a6788d4145c8ff68a433d496722e4909733d5abb441553939ea4f50533e9e172769a33d4956b19,
  0xa5fa49451986495fb4b67da4b298a5b9530f03a96f4347eea2cafd16a61d0d1f749093ecc31f4e953ca796a618c12c52a6d9e82f92ae91c5320da4ccf5a22428,
  0x392874b39c749ea314d37d9ce7b305feb51093f49ed66fa56477b2692b9cb53fe96cf13da5877a873d73a2e7586194b34cf6ff7a961182a314fb08f4b0983032,
  0x853a8d5ba58f59ed0df6ff2969eab217a46a4f6156d594ae2a2ed5355e4249c8d7e92b4857d23456c56ca3ec4dc548d9cb9c34df63ed7a75a122dd25485ce2ed,
  0x30ca78a6d3d3daca8e53d254f57afb0992f5de5245f642a5d34a7bd41eefb3d146a6
           ]) (by decide +kernel))
           (br 96
            (chk 8 4 2 2 4 14 (p512 [
  0x93450b11ab7828ff2b3054956a22c67a0ab716eb11fb255f89ed2c634ce1e9b1ce42d762d489b9c48c154e42c6194e9120b6311aeb4d8e730cf73ed034154719,
  0x2afd2dcb5286bd1fb2782a9c314ef16261becf79082eacae72fc569d28d1ce990b97391ab77e899a72e719e61d0cc524ab78a89582a8c5898aa19160a736ba49,
  0x3d21c46ab2bb24eeb4aac47d9ce439251fefb4789118ebd45ab440ceb629a282adc569650cabb22dfa75a422f4b116373bf44a917217d9215a84ae96c33ae1e1,
  0x12d535
            ]) (by decide +kernel))
            (br 138
             (chk 8 7 4 4 4 16 (p512 [
  0x244e5a33d5ae911a31519489a2828a9768ff46505678a49a2a92b4bf7385263277a448ba04c55587aa34738bead2872d588f524aa9464d11da969deb93156ea3,
  0x1a76a46c2688e733c63aca81a44d189892bed0bac8bb0fb596aa32a547da442f96e8d0e642ce79296e9b22e5bcb5621fe8b4accf1ff030d32ad6273c5d7ead27,
  0x1aa917a62ae268899ae52211a10ebd535036134446ac4a69da91538d308db0d2c7fafcd111ab15490310f251ce7fb14d120a48ac536b725a2128d3b47390321d,
  0x49e0a738b98c8b969a9c968b14b4bf4a9da1da811da951de755c91a584b15eaac6754d256963897e489a2c50bd2356262a6c19e7d4957a1469a39dda1eab117d,
  0x1093ec46b0ceb1fe5c97a
             ]) (by decide +kernel))
             (chk 9 5 3 3 6 17 (p512 [
  0x2a64a9afce91f62fa9c7aade4e172ed33c5aa650b2dc5bbd5521ee7dc845cbb4f512b5c50290c1425572689d2b19c8a3c143b626a91ce82ce5171f682c2546eb,
  0x3ad651cc8cf519a9947a193d50ed216254d6e74cf4bea7a2adda5bd0c7daab4705bdcc4796f173dea63dce923cb7a1a663d4fb3a68e73b791354c7da0b4319e6,
  0x3f521a1afc7ba42b524a4957e96adc77a125b8a9205fa3bdeeab0fdbe9165bc154616a618a951bdcef41438a4a779053be174f16e6194e29d493bd57278cb3ca,
  0x24a85c3c2ed0b2de3e95c147ba725d92b2af5973d0c548a92ee865bafc494ef3992b8787497e779ccc34e8fd54aac5361e969df334d91f1250344c5d9632522c,
  0xae9176a1a8e414f793a1f13242589133bd23490a4c168677cac85a1210f32a45fb255589550d0543c929de4acce2de1eab20a738b7559de74a2d4e1fa85d4cc3,
  0xe8187d24a954ac8d23e8773849d62ad2a57e2d60a4946f125275fa74a1c768e9939fa496168f618a939cb50c640d05a1cacef3a5161fe7ed0cb11fa5faaa87a0,
  0x25a64ad6a3ee5a52e86ab0b9525a64865ab70d2489432dd724f5fa3fcb584bb42d4d1968d19cc2c1a6619732139c3c7aa0677a72b125651d1f5bce65dafc42df,
  0xc740c81a56c53f4a5d0c90cb4a39215
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 139
         (br 81
          (chk 8 3 2 1 5 16 (p512 [
  0x596ebb90a946890798a7a999a190921296a392c638298a1a662d64f51a67fadb393a53220f5920e7a9de2dd772134282ce54a1152dceab923cad16e82a85632d,
  0xf4b9a6f4d20eed9893739e662ace71692f91ad3163054048a9372360b4310583a6e98ade7252cef1deab20ae720a1db3d51e96d316e265433be96b503adf686a,
  0x71318a9de83b4cbaa0eb514e99928a720e7fb4d6e16f394de0a26269bb4cf1f69b9cf4327aff0ff69a6eb729a7516f055087aadc9c9398aa851ab11019e96d4,
  0x11b15494869ce7da2a99bbc54b4c5ca2a4157692d0c50df683b1dda3b4469870520e75b4c61cdd6f390e78395999cc42d569769867f833eb331484ea2d276dd5,
  0x1827399e33e4a993b43fd6a30df61f684cf525769591a29982a6f21090b9dda9bccca18c333c67c34a7c846047dbe91650a1b054c96d
          ]) (by decide +kernel))
          (br 156
           (chk 9 5 3 3 5 17 (p512 [
  0x969869a2b2543443525564e763117050ff5899ea15d8d36384c8994393ed321b535b88f3a42dce66d256b694a9917ac5558a514a6091efb42c54bfcb73a5872d,
  0x52c492fb10a5b8fb5596d4356b3d1f72b4c4869625ea0b37a68e9415211a37d15942d1e558ee34cb51dd3e5f137a1a5673a2c5a9a695add4ac30e93eea6264e,
  0x374ace79988ac2cfb147aca7a9091585bb5712ea5b9d24cc14b8bfe86ab316738cf17a46b045ec845ea7aff2e2b78290520b3d5b4bd13d5fdf685c95624150d1,
  0x3b5f63ee6e738769fe4cbbc2b9330b405a61deb12b2435629e8fb90bb4a59f74da990b3fc49537858d37f9cd7a17a732348f2dc34e9e95dd47da5686a660a203,
  0xc1cdf681a0aa75d9030fe67bb481af50545882b067fa1b9c73a0a414e769ac645a66414e92f5330ad86a4a4157ad310b39a668b4f90b27e9ba8ed358d535bbac,
  0x95a65aac41ada63b5f68d0852dd0d69a06b1c150ebb10b50e0a50ca989f5c98eed7da6e24ab513f053ee068b29681a0a42d034154b4f842cfba9a06b1a0a7f52,
  0x71fe858873a4954f94e27d711724aac60a5350590a945892a2fa92bb5f63ec4a91aed2f54e1fefb478a52847da54b92068f16ea72965bd0e0a17a76846d33ec1,
  0xb54145a8508c682b1d6215a8296d7a9f046358a18a858a0b073f94e4f8ed4de62b
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 17 (p512 [
  0x64855898254d47564ed56a54296cf4c5da588b13b65a50e0a2ac855ba84264d3a69da4060a98a9c404f5b68d3a6877bec6996f4b9ea66988d342cb796a957721,
  0x4b5bd0d560fb9f94b4b3a45aa8e20a853fd0c53532c526674c2c296027aa0ab76188b50ca69da58bec58b9c496b27acb44498aab41410976a0ab53153225a82a,
  0xd64c5474dda650c3fd6e39cef1cd4e4fb4d0ba58c51a74b42c7798a853a442c77dbd6a688d36398a992664b54ba9adc42d3331505429d22d4c7315321cd0b415,
  0xd3faca6ed352cc441c53df676c550f0ad7dc34f5ac8f55357e1f676c557a34cab28e2f505559a75930dd32d1de2f6864cc96a66b729cef266779055b93353a2d,
  0xb4d5e9430857da0e0bd4291efb41c8aa4ab4aed6216ed34cd0743d6423df683a6684cf5da43c4f33d3720e81b9c618a121f594de034d1159ea9abd286ed1da53,
  0x3e12b0ac44de0282a5693a95873d11a3ed078aa06748ad9295353cde3bd155b8b77a90f10f5bb0e9a7f8a7a870135a739a71522a4ecf469aa6b711a646027da4,
  0xbc5096e83b4d030952448727da634d4d54d6eeb14b416569996ebb1522f50555a064ada6e95887913b092b274a4e5ba029bc141a75953602565d249d82bd1153,
  0xa1da430cf250a669a76c944ae1e414fba19334950122c95b56ab21280d2cfb1a705a99532067d8bd9ba128b3ac7fa0a24e53849d2d326f334f93349cd1285ce3,
  0x342ab77a0737287274142fca54166f014ac33d43808ef40cd35889bab2
           ]) (by decide +kernel))
          )
         )
         (br 133
          (br 155
           (chk 8 3 2 1 4 14 (p512 [
  0x5738ed4144fd6c82c54eb559092070553c7f3dd25109a5c7c609d6e95e9053dc82ab349286619054dab30352852b4d433ac6094a9b23ec30c12953669c0d6347,
  0xca9420a912e61a969154b5ea1567598669a0b15848aaa964696b0d4167221af53b4ef49492c0d09acac44a889a59ee50d153ae0a3456142482c65da52c26e070,
  0x4e5deed3a4b6ab2a6c1686ab2968c882c56923dd0549e7241519748b8c54f74e501a6af43f6b2828c341602748e95ed055667259450a2a82ce6065ed03524e98,
  0x5b9491d2b50da8aadc67a7444a658675c1456971879ee3056a22ac331dda5250d40c9ca2a9f14da5a72b582a6c33cf76196e4647bab339768f722cc73b60a254,
  0x3accf0c15a952c32724e6ca4e6b27b9d6ed10d
           ]) (by decide +kernel))
           (br 153
            (chk 7 2 1 1 3 12 (p512 [
  0x13b6423d4c13be2a4e45f3be32a5272e91478c8852a460b0e1e2ca8ac647bcb5563fccf7389d2eda6bd1765585dc1c9f13f0d6992133cff3de5a294e94261eb1,
  0x12130c33cefaccb4f72867bc3c75a128ca0e39c5cbad5534d4d9c8a18abb47a976779ee9c8d339c73bbd0
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 17 (p512 [
  0x358cb43f6b27b8fd61814b6182d2e022dce705bc1c998289f589d2d316182b062f5d239cd323d62bb2b6528cfc3b0c3b8652f6a62c5056997d495867aaae7327,
  0x42a4a0a43eb2a56187aa7ca3aacbb24228f05869da929eb530a9db60a7f89f76a4ad30e754d36758f5559153d5252a7392eeb6c84e7431ee5863e86887d65eac,
  0x39d0e0a294ff51ceb2adee16fa5c1cab43c82d4c4360a3d54a28672908f587b4eb22b63ca92bd232ed23f0519e7ebdc829474c9055bc847a9da86d642dc5ea66,
  0x768733acff1562e64a5d9a6bd0a5a6acaed9096b06ea4a728a8a9a6c7716ea15d90f55d8ceb27220e86d24bcd2eda8fb4c4569ab2947b68b1aa6d109f3d97ab5,
  0xe21d2112b152c47aa95a74d10118f80a8759a7c148297a528952e50a116954145f4953210ad3464b14151eab61ce49c867c0532b0901182b54957a232a99ccff,
  0x30a11eaa54569e738f57f9016394d17a5a98f5b5cd3ed314a758cf4569e778e97f9653b49529f0524ab139d0d561256996aed22a76d94a38b1295a67bd645be3,
  0x1e7b8c12f69e76a642eec616ed32f69e56c509174f3ae8e1d34facad42caed5f6c67b947a78edacd0e0a51d4f56ccf534a3a9f05232738ed2d4bb828f753d7b5,
  0xbd1debb10773a335321a928ee224a5534c72ee42435254a8aca3292d3cff43b4dda5645a9db1915955642e7a189f1725dd4cd316e1dab769a06508bd2dd174f1,
  0x3dc52d6ea9a6461ac69a0f74d76c3d190edacb9c405a68199e41c995c49096b4d5e8688bbd5642d34051952881d6483903a697a4cb4c56696738d390a4ab5588,
  0x90d3456921
            ]) (by decide +kernel))
           )
          )
          (br 130
           (br 156
            (chk 8 4 2 2 5 18 (p512 [
  0xc81a4e8084516cada6c4f97655c9cb296aa786d524b52e6a719286535595a858aed32a7ade7a0a35ab3cab2c53a26527468295f77154c4f95727146a1ade5aa1,
  0xc86d40521113bea4ea7917535247691690d1c539769955d0c30d4a8696b3fcab5c8e73b54f17281b0c5c98280daeb253c4693e83c053743503a396f49d4f8cad,
  0x9e53ccf31cc37b89f1574f0e24ec4ccfa3a2c739763eca539c5a9f633be876bed1614eeb61cbb1fe5ea6e67a2e8e44cfb30c61a6d271da8d2a6651075ca42e7a,
  0x5bd014f69e7589d28cc718e332ecc1be93f29ced53e8f1912a5284e8e74cb0cbb4794e39ca9b0c7b17cc5b4d3e19cbb214b1049406fa2fa6557272de678fb40e,
  0x10341c52b2abbbfceb20241e9e759a553c677d20262c99bd96b5f503a7a0f591fe12162d4afb40ceb5649f97f261fea53ad59bed345a94f41cb5d2af676d1c
            ]) (by decide +kernel))
            (br 150
             (chk 8 4 3 2 4 14 (p512 [
  0x4eb472c2acd2da6344a120e7faedfa93d3430e2a6897614b49264bb808b9676422e2b7c1c588bb455ce75d24a19d6a7c868e256d1434a110d2e5ce75c86b2b7,
  0xa45e55ba4bf4a3a0ea7b4eb34b1ee2668e9ba7a33d5351dd32731e7696f52893dc4a98fb39d6fb1b16759ff494868f4317251d2b8aa42486965d83fe2b4f5644,
  0xab33cbd30ce7491da28e0e52b4ca4901a38b1156e9565a7152b22aca1a495b1d483d6490d1da63a4abab3490e7a4a43474daec69a4264ca4bf57734ea630d533,
  0x1535841bd56a38
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 17 (p512 [
  0x6d1f46586b79f9630e733e96b7db5199b8bf3ecab58c47e9b4b2aea3a0e7daec1da8cb0cab0cfa6a936f42873a0ea3a59592ee73bed075dcfc679cea3cde8721,
  0xdcd3a69195e9651ce55b4d83a390946468aee39e0e53868a0253a6576d319e7f9478c907525a6a32caad8b2a3e9969a32c310e266964f83ae9aac9d45b5192b5,
  0x5ae4ea3c04619faa3ba67a33c6f21b5922a42a074730658e8eb285ae2ae743ceb1230db6adc679cefd16fa3d0e92206899b4559469e99eb1d2633372b22ec61a,
  0x6c274af299186a398244cfb51cd3848cf30dd233e0e2acb730d32284b773d667a27a2ae8efba6c9c809da1f6d1404da49cfd11e30e4e7e92b30d6e6d1125ea64,
  0xe6256e7b1a2c3161b6b02b114a508952356230df68394775c569b2b0b769a865d884c4ca713f07a98bb101b0b26d31cd4313e2acbe1771958509509095b9b440,
  0x2c6692464ab2fc3a67a8ca9f692db75a194753c679d7491a65d884a92fd34e9652484a92fdb1cf49ec36a60b654d47a19d243d5339da627eb1d256f3dac85599,
  0xc69a3f59334e8e284d1327478c96d2db5753d631ce8cb17475bd24698c144cd318234de4ab274da2f6899a7099e8b291b6d2ca899a644d0358cf44fcd344dceb,
  0x951a674a337d27f0f1ee425195d936a10fd3a45f50ec28c89908abb26d4255d3f173095bd1c40d0f539734d16aa78fd5ed576797d5accf2847e922a52
             ]) (by decide +kernel))
            )
           )
           (br 127
            (br 150
             (chk 8 5 2 2 5 14 (p512 [
  0x1202ab5fd347ba42b4a9214b21296f72a5325345597e7b8eaa1dc43dd3db8983490ea62c857a7687bd35713b4a19cd1c9ea4274a9233cbd262d31dab7a99eab1,
  0xcbd5ae022d4ed262bba0e8fb4c7aade721df31146c498a69d2c294d23d87541cad698ad5b98abb0d2a596e5eae6420a9a7a56ab50cb57b8c320e5bc05151372,
  0x52c4f9826d3145da97213f4899fa7b8893f55290869b0cb53ee969c869c04ef3f5135ddc45c942c79312de429cbb4a9895315867a852b
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 19 (p512 [
  0xa2a37a1cb28a53b52a4053143d2c31cb780a2a76a8c508bbcfd3323f4faaafa5dd01a5c84768529f74d50d1c908f64487dc854a52c61c857a5887d76d4da739,
  0x531773f508ea99b4e4347146618efb7aa67aa02a38264ed2ad4f51e662fb6f405863b5934cddf4d2c477d4c76d0df62c4bd48495d4d317387b5f48aa02950bd8,
  0x55da64057a614b7a95012f66241cfb4041e576d32aac39f8ef0ee562b45acc57f4b90d342e3695557ab68ed202bfa68a49da2c4ed95c25019e875264a69da1cd,
  0x9de6156f9fdf44c84fa94737798a18b6d5e85dea69fa022dd7abb6984495a735fd5426cb72fd8618a7d9373d4c4e669c3c61976132b577861dbd0f5b98a5dd01,
  0x44cd7f15a19492d2425497d8a987cf67e186a5c3cfb1535faf4ed9584caed01214bf0c5b79535ccbf4050a5cd77a513239976c89daa117a998bd5cd76b51a6b7,
  0xacc4584a5c7e127a9fa99034e62b0a1f5384bb45ab029893380af67a5243ee7a213614053d5eccced8a8bf4cd0143cb98a952e027e85f9e4b54f5015e8fb76cc,
  0x3c255a66796f3d76c847d8fd1eafb43cb5a5861a34b57b8619a76f0dafd3ddda1a681a34b51e4c35e9552345b87a46952a5aeb01424b55f8fb1de285a67ea1e5,
  0xdafd5945bc047dbd44ad0f2c2c497d5cd4b43d2bb2af6127a9432dc7daab3380cf45b9a63a8b543d9eca869b0c879169896e95d9434d867b8c52dcd3b2cf57a5,
  0x22eaa34d
             ]) (by decide +kernel))
            )
            (chk 7 4 2 1 4 13 (p512 [
  0x3a68b0cf5199bc24bd9d69f88711e3f96aa3458b52867dad22dd254b5468cb9c5d873a4b8354d474b838ab23255a2d257bce4738b79fab675a9a4650d7ba5b21,
  0xac7da0e892d627553dcb18d149def2d2f254d7bc0b2230cd343467c9c83cb5134dee212d4dd4a83dc581b2cf412bb2a857122e2634c898e7c8c9c509a71f9e8d,
  0xa344c83a56117334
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
private theorem c0_sub_11 : ClosedState 218 (0x2000000000000000000000000041800000000000000000000000000, 0x1008220000003e020000000000000000000000000) :=
  (br 146
   (br 142
    (br 155
     (chk 8 3 2 1 4 16 (p512 [
  0xf9e8b3264b93044198259b3c81748b30ed878eb73adc9f1d6ab5f8cf3d4ed3e56219e60c2c3b61675a8eb37ba842228cbdcd399a2e9d87abe450d9f1f3ddd6a3,
  0xb619669dbde223de620c35abdc4cdee7e9670f2fd8243cab2ccc358852dcf1f43da69b1d2739da21ecf19ef7434f96090f45e62eb0f9156eb84a32988b4be50,
  0x7ea4e8c95e305ef0b59919216fd3de769f0f53896974895acc7c9ea95b0c74b4f220f30b4d53b0d377cae22216cf1e476acda214e7d2ccd160a643b5666790f1,
  0x7b90242c53def0f88aa4c121e698d345cef3dc58c2d5634cf954a3c30d9e559d243caf1a6e921e8f2ad6234cef3de629d16a45d3f3e5a63a5862ae44616c37b8,
  0x21ed31d27791730e62
     ]) (by decide +kernel))
     (br 80
      (chk 8 5 3 2 3 18 (p512 [
  0xb7b855a7ad313b75a2644d56bf1137ca7e83aec20ebf4e8d3a9cc4f22dc85b4c7ba0f0f58858956858f72c4b759d4473a67315c90714f69bf47cccc99bdd46ed,
  0xbc537c885977533dd6a31c8bc4d0309d81c2da62ad0319e18eb333e8693a670b87ac4a9af62acf941c2dc9339a9e41d3e89d4c83a267edf57e33c5f48f43d7ea,
  0xee232f734cef43cfd4e481272e7898acba4e7145131d673a04f785aac7499e7c875add13146899a245d13beb9c34d6e629ee67c3d5644d8e991532ad0a256899,
  0xa9a741ccb542e067bae4274ebb793b2e474a764e9730b5ba0439cb7ac8f233e6233cd3a9be4c71025c8817398e679f29f028dce5fbe62e2fd194264e3ae1e3e5,
  0x232cf042d2d0f678b5104932dc49a0e7eafdce33eb221e2896a8ca9ecf
      ]) (by decide +kernel))
      (br 81
       (chk 8 4 2 1 4 16 (p512 [
  0x22dcc788c64a79da7c93544d075a91744da63b4c14463216ab73e4fd1364cc344ca7442ae4869d66993a9f73cec2c5f286867ce4813e511434b58993f4cdeeab,
  0xb5a1c0ced5c82ecc181ca45d9fab999b9c8389f30d026296a19f03207171eaeb4245ba8ea998f071ce40d6e4f90361ae4c52266199ea914767ad6a20eae733d8,
  0x9699947132fd8987ebb458be62ed32729493f4a4f23e87589332a921e96a7113e61a0e41ddad14e85a93671186d1445321c4f93f5822be2fc9fa58c18ba261e4,
  0x795f4beaa4c12e431c8b4ea1b1319e899db0713e47d136790776baca9a8e133293ad6e23d5213658a630361ad441e
       ]) (by decide +kernel))
       (br 79
        (chk 8 4 2 2 3 15 (p512 [
  0x89833da9c645f9a6c7060846c381a161830b0eac38c94b42dce2d4e71065aabf031cf3b59ae473888c9d1775919618eb08f75b4ccf1d71916a8cad2b339e16ab,
  0xd2b71d2c320677ac61a17ea8a7a93c0ceb1d70b47b4c629096893109d81afc852661ae72ea9e88f3f5a217e74af4a89a2a92d48ba7676986810eb3457e74a746,
  0xbec0c2a5870d11781987530d17596641c58a6303a98b1869313dd0d3147d61ad45894b1f4f55b9d21e5fa2c441c0ce90f2fda985f9a2549
        ]) (by decide +kernel))
        (br 85
         (chk 8 3 2 1 3 13 (p512 [
  0xd16967c3dee3d4f72dd6b3109323cf2315194088511e34dd30f5884dbdc7b9628f2dd6a3e50b0b37bc644cdeea99db0f548eb3e50b0d153d337498b0f39d3311,
  0x7854a1e8f1d23d4e91b4d11a269a761e992893344c8f3e4d33c90b33c3d4ca995aac47e874ac4bd25289a1a8b96279c88693b4bd17aa90ef3d5524e944b1b490,
  0x347acf4265d69fbdc2ccf27485b9e5135a83a4a23f4b78c96a75548fd5c90b45c89d7c2ddd23be270f1dee74cb4426e1e6992642c678f5b48d136c3cf94c90f4,
  0xfd2fcf55
         ]) (by decide +kernel))
         (br 88
          (chk 8 3 2 2 5 14 (p512 [
  0x7add3a52d174cd130d63e526d35385bc348116e7521e769a69d42d367907aa3cbb34d325388f21e85bd4f716e77b4d3a40c60c2d07133618c185a0f0f34d36b5,
  0x14750b68590f5f90769a76fa510b73697a2968bc0d132670b87907444ed3bcf9698711ea4ce170f4c83f8b385a2f0f07cc1d2659b4c818714350b3b5a60f6718,
  0x839c483adc81b4c76c3d2641d0320ed32d6849db0f4dafc6994e34d0f21e8f4e90b18e2cd3ad34c818f0f34d0a9318641e1e69a743a5a699b484c893638bf47a,
  0x8f16e619ed5b1670b18685a6c5c9d23e60e1728520e5ba75263a441cf9389d29d1667cca5322224ca154e40c81a1e83a4d36d308316ec320e8b986d343d3a1d2,
  0x3a4
          ]) (by decide +kernel))
          (chk 9 5 3 3 4 17 (p512 [
  0xed8641d295bb45691845ba271169868dbc3caa260cf50d0d33be06869d650e1e0fe86c0cf918686aa29d5390f2f4c157c4dce0cf86bdc86c445ba9ac13d56a99,
  0xb381a1ec30870b29687a0ecf5488f42c346064362285adc6088f3aa22c35aa6c858b768899b0ccf7b8d122ceb24d07898c32dce910ba4b045b9ef113c8be8f21,
  0x5e8b7436228f30d6aa90d24197e678c71262dd7e73a057a6883991940afc8c9d247b443c9a66890f53881a3e87afd6f314e9070f4989a29d17e8cb058a1d2d30,
  0x2dc5ba0e49a047490f34d8652d9f3117a619263a61f11b482fd397ea748f1a5292dc679865e94f5b8b716f07215021a5a35116683c463233c223033d57eb7151,
  0xe20e7143c40d1743ce2bf3a4f2b798a743ac839ea715fa261a4b330c4d606bd989076886b07d45a62849eebd21b1153ad441ce93a8c3498e93295954e2233d07,
  0xe8af83c65021c44fe1e8cb0ce719eaf18659ae461a04898f244cbf33ceb838af47bb5a2296c31537e8cf879a643d4f91089bf58629e2e4eca767da42d2712e57,
  0xc7182813cc3ce75e8810f3032ecd33dc988f710b0340a4c8b0faed5ca9c3f50b8cad233e0e206b7127532bc3a97b690a7c0d1341e96959d7195f8b73b4fd17e7,
  0x43cbf1ce2fce72168396719a89a2b934c739f240cef424898
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 136
     (br 140
      (chk 8 3 2 2 3 14 (p512 [
  0x64b4cf2aced9da8c75abe748e91d71757c699d63adee6191751a17614790b20685b0481cfc85ace6e30d0b63885986f745c2460327122b35590b204c75d6769f,
  0xa70b45d2226ebf1d68f26d9e2fc7334c5fa167b9a68f498439cd075b83ddd70b55ab494903488a9b69334065a23c40e529bb3d5a4a533768afd4cc78387b4055,
  0xd20e2bd1e56a9b1512cd7a287912d626186ab7b9da186ab80a9c23d6a9b9566189150d6d1eeed2add63a46199e731daab4a5662da768bd89d4e0ea90bf43a2e1,
  0x34e4e30a442cd22ab2d420e7d2457a608c12bc83122ab7b8815b5
      ]) (by decide +kernel))
      (br 155
       (chk 9 3 2 2 5 18 (p512 [
  0xe4e7b48c15aac65621b6f3bca9a1693966b52a67c8b18aa4ebf9d85b97a9b5844db9cd32b4bf16e26d033b4fc0c28ea97b9a69d85a8f939cb3bda6c5bcee06a3,
  0xb61630c54716bd8d31ce672a706b11667c9855b50d39e1759216f74d8bd434c15f8a6b0c569525358630d7abf166699155492ae92b2564f22b42fc915669a239,
  0xd32b293ad6168b9ef3b0b59987cccd5674885be4ef698489f26996a738f274c2d661667c99e74c2d0961cac345431ce5ab04f916a59a5487a9e5aaa4254f759a,
  0x99e8a96e9b22a96a4e3de66a9935555537c9a6ad55c2c5f967879ce4b49b1dea99e50915284ad499b9c216b28488abb4f9589d2ab85d0c9392731c939f28a9d2,
  0xfaba4eb373849dce69acd5a54c45454b39ee7939d3627cd30b3aca134f07360a6c7396ead5a90f4254f49c9f12a585ee77b3c298b1a7be459c854a9d3151327c,
  0x24e9fdad4724ea88857ba1276c3ca9b4ce729e5492d1da299a34f31d663e48a9f2b13a5a60a
       ]) (by decide +kernel))
       (br 157
        (chk 8 3 2 2 3 15 (p512 [
  0x62ab2745c49d17219632d2fc85bdd5634d8e1a755819029f2b22a64fd849b262b13a9591625fd36aa2c4b734ebe42cef21615acf2f5ee80cb55634e5240502b5,
  0x8890a26b3c2c85c0457922ed242f9558f941c699f283ded0d63cb44357f4f206638b186a9e44e5a16f0d31da621b1355d7c75862a1654c4ceb28d56f723e69a1,
  0x13f3bc85b1d2912777a02819532aced2c57e4fd03162639f249d03a9956bfbdd54809a65
        ]) (by decide +kernel))
        (br 150
         (chk 7 4 2 1 4 14 (p512 [
  0x949dda4fd2742df22a451eb30b216a3bac85c9dee3bcf995aac859d65f9671d3013b485be5561230b3e4832fd8e42def432baaf90721b779fab2a98ef3de8713,
  0x9d1733e7e2de162ed0b34e660bf7bccd863dd0b5889995c3458a4241c3c9870f20ebf99a4e5d9073bcbf95b1c34e662fe4e8589092b0b45d2734dde16f689535,
  0x13f49c45dd6f93bcacc2c3e616b10eb64475d660e39e1642def6122e4
         ]) (by decide +kernel))
         (br 85
          (chk 7 3 2 2 4 16 (p512 [
  0xa42501878b3a42eb50eaa28699bad7eafc9c8a9ce67a126993322aa3a4f5576a1a42df32b147698abaaaa9a86e74fdde5f893a8eeb3be167cc4c30c6d4c666f7,
  0x319e698cf5455373921a3a530b0d37cc5c4ceb2b3a4230b4d2cc3697b012167396b4d6de2f6a6eb4ccc32faa687353ea6ed8797e8bd0c19ea1cceb2b095d9fa6,
  0x575010e754e033
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 16 (p512 [
  0x9cea2623ed557a8f17a13573da555819ef29212b5a6a4fd314d62639e664ccef95d7ec24a5010ea207814ad47868ba9ab9c1f5095eaba2c781424d194c3d02b5,
  0x88752be49dce40d1faae05474cc5a4eb31868b72f49895f3ad4d425319f8b4a9b7f9aaaa556870326685bde522fae72c5552642b5ce44cbeb9c834c8e758886b,
  0x39c95a075f4ce1abf2062fe869f899c2d8f0f13f50dce878d327f6750d1316ebf819da7bca55a790c13ea1283881a65272dd5a306ba43d555a69a17ad339cad9,
  0x8da1cf0d69a1e75588819d7532cc95a9cc72c4589663eb4cbf0d331d7e9f5e95f16eafcc5335a440d6e4fcfc608b3cfd4786b9c5ea2e40ce73e6a64389f638ed,
  0x698a7ed345cbf63c3c768e91d51e4fc8123cc3738ed87830dce87bb52a49c7d4a43ec35822bf0d5a47695f86b4d550e30f15f86a8e63898c35ce31c81879b4be,
  0xb859514c4a697ef734ce93b6661dec13acbf0bfa69828f2cc4897eb690e90cd420e067394f204bf60a53333221d6914244db0d0253c8334d1f3fa989b16630e6,
  0x4c679a6bb13340dce698d35ea2e2644d033e55316d5750d8197621b033e56649d33a9b9c2c4bb24d21739278b97b435335bb4e575f075d367e2f4ef84a9e7b92,
  0x352629aa1aa9d54a9df4aaa2f4326aa8a8ea98a33347854e070d11f44e128696911d0d81ab4ed94b9c1cf6b26d6319e8b9cf3527eaad0e062ecd399886ab6e73,
  0x2069f2dcc34367e15383bac43553a3a6b2b26a618912f6a6a3c9d1f12981a3f43129a3a86bda1b135fd5440d3f8baaaae92717d81a564ae8ea9cfc9fcc61a2a7,
  0x206b5b1ec1a2f3f22f3542c5e9675467e54d5b988bd9a9441df2b39af64f8c32f4599f2c7207299a8b147d139897b
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 148
      (br 140
       (chk 8 4 2 2 5 15 (p512 [
  0xd13657bf5225a89b29e26d6a33dee7d5e87e9ee932dcea216fb39d5ac113a2757e5596a22a99bed534ecfd768b53ac2d6067e9dacf8b8ad26e734ecfd53dcea3,
  0x6b37e877c2cc3216793b44edce8bafd6f6113d3d9ce3dcfb1cea9a46c233cf74fcfba888aae49b5448b9ce26d9e13d035994f5562a915e9a2ad14f73a161873,
  0xbd1ee55aa4b5678cab3cbd3b461d3ca7b9e7e2f4a79ee81bf4b1a9e7a8f585add67511da42cc353e2a2add617a5cc4d4f73848af49d3b59e1ece729e9db3c33e,
  0xb73f48aa7e67af4b3aae61ac6a48eb8bcf467a7f3514939917b1a275d18636839d733d2750276b447b9ce2fced5b9d21fa7ba06
       ]) (by decide +kernel))
       (br 90
        (chk 7 4 2 1 4 15 (p512 [
  0xf555364a9322fd0b26485b0e2ee91323056217a9b2cc9926ec3162ab7483fd4442ea2afcdd9ef719e212cf09b9f74d2ec2d6208fade06cf06da69327dc2d02f5,
  0x8ac4518c556547738c185bec1d44d96e9d4f4bd758eb1a3030e2bb9f887cd48fa6b03678a897b4b2ec67c0d813ee162f66242c39d9e39e7e33e630358c245890,
  0x314a942cacd344c56e859d49929aac85a9
        ]) (by decide +kernel))
        (br 170
         (chk 8 4 2 1 4 13 (p512 [
  0xe33c57a6e87c2c85cad562ed0d6984dc54c10ad8ac2df6b10fb8aa26a485f9cead18a5b95f51df61cd4f5f9f6c21637da26ad2f56158847d9156c254f44e62f9,
  0x5662878ad0ad8a9159cbb48128e9917ac173bec2ddce8789d2a60640c998cf3aea3090ab34da2e94c9033a57a2054d7dc2c688499670b4342ce6558616bb4adc,
  0x11f2f57e4cc0cef12a3162a6084e9a2a8c0c67aa275c25322b4295eb9c69bb489a669baa24
         ]) (by decide +kernel))
         (br 60
          (chk 9 4 2 2 4 19 (p512 [
  0xd608712b49b3bc2e53a5655ae72ac61b4d4642c4353d2b29da169d73869cc5f21665d93647b9d1f1f24dcdd5b0321660bbc77a16849870f18b50e0677c5d6eb1,
  0x2684a1a99169566128fd0dce4dce70f70f21a604f538a642ecb937ab2ad8589f8bb81d0c5dbbc1c5f2991f2ac8ab2167c9bc7cd1d59c8ab62e3e43ed5a733dd0,
  0x75a2e55a1e9d1f28bad2ad98adc2dd7226d0f34e9a186fb9e8a7a44bd10da5a7473a2eac9333dd8db496ead98bb43ed37a19134c95a559a613aef26c779f28f2,
  0xbe44dc7cd3d3ba5c2c5bcb34fd3d28dceefb085ea16e7608d34fc619a685d8473b063e3a4e7216c18790b3e4858fd3e5a65fd84c109960c3e2e305172f4f91a6,
  0xe562b256cc61e26e733ddf239cfd17a699fa731a74f27e98c362e2647b3f474932568b931cc3b0a4616ab086a16e734e062f5de17a56c54389ec38acc34e1240,
  0xa5164ea1f3153af4b089d519d21097da06629a634e2a8f14659afc69c7c98c3ce61334ad1f7ea2ae7a79137b8b91670f34e16c3212425159b8629a70d8990d44,
  0x9de539a65c8c13a976a31fa4353d3f58a4e8bb2455a992161a6910c2c7458d3265761fb614c53a161305322e53ae724c49c2d661723ea12e73e41f5ce7cb045,
  0x2e48f3044092a5ca9c6
          ]) (by decide +kernel))
          (br 200
           (chk 9 5 3 2 4 20 (p512 [
  0x24254f2040ca2aa9ac87ed66862c4a9624c4dd5599e8769f285ab49d216c52b262875548ed5697e424ed4eb4442f02c69813d692ba8f52b67a9c89dacac4a37d,
  0x627573da44e5331de9ca7e75b9c3d509819d699a26bf113a5a7e7693f4e5a64cd7f572664551f45da64cd7f4f0d328d6319e68accbd30e967b8f55895f5fcdec,
  0x589223eaf62e4556729b0f29a7e8b17d98f2dcfd558655ecdc878d158a26434fd2f4cad3858b10d11c6969ca747d0992ea7ac527286939456b2a7a62ad0714e9,
  0xccc3dcfb4891598cdc618cf30cd3a5aa62fe8713769031da3b4faa68b73aaa41b69a51ac4fd0b17d895344f5558f93ada6991762c4ed5f8fb44d5669ab44c4e2,
  0xd0f7388ad3d1f43cb3cdcf96987e95b5929e87a4c4397ab755c2c40a7e306bf30d3f819ee8991544c4c95f8aa127ec3c534eb5590f5fcdd9e21e7d8f73ef3aab,
  0xc5996b23d365b87eaf59581898a6ebd1ce5b9daadc0952605511d668e143f6d65bccd15152a7a9659dcf31ac8c32c67b0f14f3dceba898f2dcd6d645997a5bcd,
  0xc2975981a3ee734c2a55a2ed4713af8ac96f0334c819ef2b5ac5e96eeb9b8b117a48963619eafc1fa7cb4cc31f2eb8ba1299833e129cbbcf989861cdd137baa,
  0x134fd171a71f2b2566cebacac81a3e9b2067ea128faeebe10d3f509ac8ebb0ddc4af0b679bb9c7396b0b45d564f53dd62408fd4257a3f5f23dcfd768aca2e7cc,
  0x3f4bd1faed13f81a26f921254cb0c26eac1939bb97760f02989619e9471fb9dac8b0ab2a8a87
           ]) (by decide +kernel))
           (br 180
            (chk 9 3 2 2 4 16 (p512 [
  0x5b02710e2c119f092128bcc4cabd12217ecf3e6121f65fa2e9d7a8ef878f91b62a212cf45ce73e44884cc2cf9368f94ed347c9153e71aa6ab47a97256cf4a2b1,
  0x6555d84d11fb0f186d34c8c5264bb3f4868b32e50e517384eb4c3d29e779f2ab0ca5cd656e0ea95264f9435830b0da75915544e22b58222a711d4a99890f3f48,
  0x3214f7ec5d0f608ad988304ed3ad72813e43e522ad068a04f9a5a72c0a74609f4689da990bf1fb4b40ea268a62609d4a2e710d26c9d6199e204cf0f467d45fa0,
  0x1a6a344ddb530f7559a6424fb26430e12650a91970284a06c229e7dc5d82f9075819de7685196e9d2b4d12e6c24fd9d3b4679cc67d3ea220481b4453f2aacd45,
  0xc2de1e7b76ddc7ba1e7e8b928cf73f5da2c6acbed0321abf22a28e1a7e982a79d62e1a30f0c17d9571734d32c327e3ed824ac819fb0f2fd9e4c4fd07b7d9de95,
  0x2b57ecf1822fcd643c91274f61a30f4c90f2fc41b3c992d
            ]) (by decide +kernel))
            (chk 9 5 3 2 5 18 (p512 [
  0x7bb44e855b3d322a49d3a9dac36889d2b5370ab479270b0f97da1e698f95f881ab5ea3d5132b3094ea7b81588eb1270b162525b17cafc85bec7e93d7db0d8251,
  0x8c993a8a1a6ae77c87cb9c7bbed7a39ca35b915076a1ab2fb27b0f588b70e2b0be4751ce7cac57ec10bf67875858d21647ba7f497c8f94f50d6188107b4cb3c7,
  0xa92e4689d61642c9d2a4bd1231513950da2b361d6484821ac891b098158559302958a93d3448ad843445b593689d2ba9fa7381425f2b11ce26ca7618c33f5322,
  0x98556cf7858b93dbf48fbd486bb677611da2a876a2ab91f6a9408ed68ce4618a91b539246c2c29f33d12268943758d143d668a848d84691ec5493777a86d1bb8,
  0x1ee77842ecee7849d67a867d2cf7a78b1ab4a922f4f1f6f79f885d3e6a55c912745ca54a7a8c7dbdcc0ac67ba7f6727ea7aeebf29e7b90b4ab0e6e1a2e733c86,
  0x1f3634ed0db3ab74b4fc858994e95ad1
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 154
       (br 155
        (chk 8 5 3 3 6 17 (p512 [
  0xe30481a0260ad62e678ab2645a8ab74acc2f91e74b3c5ab0616604678fb4c9d2819830b0997ac5ed240d1720667a8c81b051f7389d182749eebd8c90b43ddac3,
  0xde1623df22fe47c2d3b11f175888f2b247a1cbf212859312fcf947a7c599f2b17387b97ebd2168bac45fb9e87031474f9561627cc0d1f3acfb7391767a8caaa3,
  0x76ac6163f62e4f63e42d2795b9c34c56cc4eb8b862aadf22e5ce21e16fb1f2465ee464ab7482d5ef0b216ed75855be5173d50b7d9212fdcf4313e21c6723c9b3,
  0xd315a5a8e92ae87598eb2ac55a32b596ab334d7a1ccc11ee87accd358c2c5a55585a7e678f775a429887bc2e32ed0d342431d5669ac431d42f78590b8fbe43ac
        ]) (by decide +kernel))
        (br 140
         (chk 7 3 2 1 3 14 (p512 [
  0x10c73ad2250a42515590b4f87bafd0b2ec89a7a7bcfd1e1d6f74cd172cd4614b89dbd9eed1ee8b84115291678e70e2909ec48acccf569d2bd1ce4f4415e95ac1,
  0x618b928cc573cf489986578eb8ba742edd6599ee284d
         ]) (by decide +kernel))
         (chk 9 3 2 2 4 17 (p512 [
  0x3d177e8eb3f616b9b4843d7e42c85976899947ba269928c89a168f1f285a745a8bd647daf647a2ea9cc47e8734ea448790f598fb9f90f21eb3a491798ae542ed,
  0xda33cb1a5967564b1536f7498794628ca8a62318997b45d0b39cf72dea99eea4c3c759f6a4951524bd9ef612f753898eb8b8f75251798ab49f93f898a98789fc,
  0x4fe872127e6085cd0e425fad4b11315899ea124250b1e1e40c4ad3f7e9617ad4439d9e759833918674cc6d3170ad7ca4e999331defb34d0e3ad4f27eb12debf0,
  0xc85cf0f2c2908bd75890b9d9e2e4bf6097f4e4cf2885857ecf26267ac467a654252d3f4c4a33046798299146b7a165684cc050b2b55630573212165cba56a52c,
  0x4266aea1b0d662f4b53dcb1609017589b0f54c96a50a745f5eea9aad9e3454f1555e8b33dccf58ab4c19094b2022034baa994b50eb3699e60a0456c4c59ac45c,
  0xeab5013046097afd85939206bd9033e66627b039fc254616a3e4fb3ad3b133050b9089d146a19d775122a9c4c89a430b8fb9c144a12d562809ee18ef51ee58af,
  0x421629fa3be5f70b16154ef64e4bda864ea38eb3e49ea8f132f65a8b13e6661725ec0e7ead3f45f868d4cb92ad1e4c462cb3aeac4b92f55b27849033ac67ab65,
  0x69a849cd56272118f1f202749322f4d1a98a1544d1405214e92156972484fd242bd152c33a4b104ed3df2a698f53d6fadd2d69698f73bca39ee93af4a689d2b5,
  0x2fd42fb34c81e04eb0fb93cc44f5869d9275597b0c77ba8e2f68f28f4233d7b98d2d555f855a85a71317f93861becd313b7d899
         ]) (by decide +kernel))
        )
       )
       (br 157
        (br 118
         (chk 9 5 3 3 4 20 (p512 [
  0x1242e74b5199c87da92ad989215bcf74c69e2ed633ad6f431136993634d4e1a7137ea1a44d33839137b8b939c54bdc5c9cf397d875c1d133ee321731345e86a3,
  0xc96e3e5fa7b8bd39cd31a67d9ee993f626a72662449d44e0e7e8794f5072f361486a62b4759672115aef22a83a434f85c647ca168c8d17e8eb3e5321430b7b92,
  0x6e8f90e899534c4994b481839f22dcb1152589ce93a747ea173724281189173f490aae7cc2c5dc1e9e226bf2e50b7ba8434df67c8d3498fb26e4e5f677a1b174,
  0x5696e5ecb739d5f137313dc7ebf15a5587d165ee274812ac34c9b58902558fd7e34c831a70d3dc85a0f3363961157312b5722ac568fc588ad55a6263ae672fb2,
  0xe7eae6d2434274ab59c2c69cad36e72628b9fa8a9592ab6185cdc57a2a85885b442be167b8fc595587eaac73ce5722f6b33e51545d0763cb4a49273da6234ca9,
  0xb3f4346167ed25311fd54292d1244c7859de2ae276927aac90b13b394f468a429e9e6fa274f94c4564874e8b1a4922256623faa89cc2cfd107589229d1f28116,
  0x10b3f4f905bc7d4f4e6167e913afdf42c49134616899de22a7590f0
         ]) (by decide +kernel))
         (chk 9 3 2 2 5 15 (p512 [
  0xee4250def2d639031a67ea065847db04ad858d390d647d8fd699662ce3f6b1fa42d6640d1c81a2e908b3a7d833de9b431ce81851e2afb40d3e7b8cf8fa8e6ef9,
  0xe8fd2d5f2f6a79eeaf851b4cfb5890742cd34fa8451869a86b2498a1c5d073dd7e2729fbec89b4ed7690d35ee2628efb99a3e34e17551f616359d09079889f3,
  0x62a853a44c369fa51b4c628da7a86f24c7b568e77e873c4c9f51d2c89d7c4c9469cbed563f54d3ecb0a16abaa85694698e850122f210b7ce62e80a9f539683da,
  0xcf6a197d55507a490148449abcef5ebee174d1033ed7e678cf7389f0b2b79eb4b20e4fa3ea9d7c58a020f59e41d616290744d6f3dd7f690e2519392c5ce7d9a6,
  0x321216f53a49cbde5ab116a9ba5a13e809829896afb16980a6303203075e8ab404998a4ac4bd819ead319e7b98e484d35e9632d16252e425e969a4ad4127273b,
  0x6b9d692cd378591522a53e96b4c2c52d724ec5c42dd337818bd2167398251c545694686cc5f626e56c2dea305377b873aaa8bc34c13d4435cf31838e74c4bd26,
  0x1131f7153bcfd41c19e42305fa5b867262d32ee024f4673ecbf39e061cf032ecc758e8631e0f171a68b88
         ]) (by decide +kernel))
        )
        (br 124
         (br 150
          (chk 8 4 2 2 3 15 (p512 [
  0xcc2d212b30730d1f3de66c70b78b89f2bccf858bf2ed3f7d8739a71731e67c2c34e2e56617a15885ba4f0b808eb2a4b734e621a6739f685c5e4215b59485eeab,
  0x2eb3370d32bd0b3057a5994624ef52fcd35886d20e6991e9f508b312726ce651bed5a0a13eb2a939230b2029086fb6a4efb4c8a69433749cbf4851f3de86296a,
  0x2e30d1f1a68fa4eeb22efb3df424544c6bb17d69015a461a2efb3dc8ba0298a3e9a2db3932280d9cf7858eb34c69adcc31a67596ea31a6619b1a688b20cb367c,
  0x9ebacfb296b39a63ecd3438af19ea158c2c64469c86
          ]) (by decide +kernel))
          (br 155
           (chk 9 3 1 1 5 20 (p512 [
  0x775a66424629312c521ac8a940c5ce70ba34d554f8b13acff477d8c539c548fd6096e50a0480a7a54e13590fa8b91652d8622d3ebf819037b85bbacf73ed56a3,
  0x74ed22e9f8dead1868f7d8812c2ed0c33f52a588b33b55b59101acacf532dc34d1e23d3e8785aac58966314c7304832cd4261a8e81a3ef714d1a6628f2679cf1,
  0x4293aa12123b5429925562d31ce22ea5adce723f5381845e96a9c0d8654d039389892739ccf39bad1730e861870345e56bf069cac29da6418e6eb50e2e31c40a,
  0x2cd8ea122e7d8b32a61653c8b9369f16f3f0b727d4f859ce759f68ba1cafa58c518a8f2bcb319d2a16ea1202a3c545b8b75090156523179e88badd479089d065,
  0xa30c9b29ac686fb13226d6e1f6c19e857a649f4a84da2e8f91fb1bac5bc0cfb4389521cad16e6533c9d5988badca9a644fbec75ace422bd6209ba6a2e41ac69f,
  0x33c9faa1c5ca1d1c639865362a9095339d47486be16243c5cc35488baf4c36287993893ac4a92fe5795941ccc20d5f53858ad314c313f8bc8427ce7569534b17,
  0x9ec0d1f0c
           ]) (by decide +kernel))
           (br 85
            (chk 7 2 1 1 4 14 (p512 [
  0xf938d350dce9f3dc4e656132952c401791576675552e165f9ef4f24e769867582a54661bec5aec6eb30290d0e2e7ba2633cbf44c51a04ed2dc98a273953ea73f,
  0x7a177b095afccf8b8993accf0998bb9e4e858fb39c5d9a717579cc1fae734d5f1a6afb174b297432be67cae2e2de3ee7b1742e4f3910ba186191e56becd311f5,
  0x2864c54390c5d3355c5799e39cfb56c9c4ad275f9275
            ]) (by decide +kernel))
            (br 99
             (chk 7 3 2 2 4 12 (p512 [
  0x918685c9c28e8f337da3e7b93383a7cb68508a1c79eafb28f13b08d3b48a73143e8b183a9ed39c88399193bee6220e47d2d5385828d3e6193263f32a9bee8717,
  0x52c57aaa93c2d4f4c53f0a158c1c5d90e50caf5e88f0833950d3214e7a8ee8f26c84a163b9369928d86fb226bf1627a93
             ]) (by decide +kernel))
             (chk 9 5 3 2 6 17 (p512 [
  0xe67f531012a6bf50cc58b93f4c5214244a9332761d348b93345d7a6197d5ae4f0b302988b150899909c89e4a10bd3c94389142c8d36c2133d09e4a1a9d1df69d,
  0x81a6ceb5f96e6998ae75094b4f49897a62d84459466196b3b450cf52b4e531b0d7d4311e23d433acd38ba0e2d2bd5791750c56c857e405332c2989877b10361c,
  0x3cd1c1a47d3cad218b4b4ae7256ceb1d7699fa87177389faa70349d4321281cad1719e58c4c51a4242d03438878b883adca5917175f98ad3136425628b90322c,
  0xf074cd2b9f95989da41bd2b22c4acbd45c5e0e64483c5e275f6984e5596999f0744d4314b83a6675cfcb6a272b27284a07272271f202b0abe2f47520e89dbd53,
  0xa2e212a4df67e19f1f49dd616ceb89a86535171d753959012c52128e9f90342ea622f4f2fd3fbe9940fab783a2627e166952b8b9e48096229a83c2e667e9d622,
  0x39033ac93a96711d68773c5c9c87193a86438bd24e75977a59757f130d399a5639e0e1c626203034e62e0bd4995f1754bec4392a304bd4ad177da870ba9a3ca9,
  0xb2314b6439272848731672e724e49d774ad135647d9eafca69cf311465d986454bd2d250aa5f73f8b92706b5b98a4dccc50cac35a7e5fa4e50d2734e13033ac8,
  0x8e20f4b2972720f2b25689a4e7bd1d7e49cb7a569cc2c2b4f234ca34f90b10b3cb0cafccce62867226673aad1df62731324efb7386197b2720660987391872b2,
  0x7594b175691d77b53e7e0bb1345e8644d0795afd0b0c51867b5397e0dac1589072c552264ed2c47b57bec3a94f15f3cc9c38cac839873fa68b72ab0b49c61c4e,
  0x50c519faa12268f946afa9c5da06459d6b7226a7a0eaf16e40d76b118a6096e7ea0f2b20e75a569b089d2d0156606
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 118
          (br 152
           (chk 7 4 2 1 4 12 (p512 [
  0x154d377d86d1e61a3ddfb592ee90d344557e7599e5ba5a738e72fd2d9fa3e39e270725a5647716393afc28ab4a9a7f0734c83a7ea37d8d320e86cfe2654e8717,
  0x2265195a54d515556199bec644a17da5af71eefd16f44d6
           ]) (by decide +kernel))
           (br 155
            (chk 6 3 2 2 4 13 (p512 [
  0xca5c55434accf0a95ebac9c8e73f46896f2145a5caac6995739aca321665bd64f74656b0b34a9ef3975a2b0b22e67a1a16667e467290d1c3447bace167da7f4d,
  0x3e
            ]) (by decide +kernel))
            (br 80
             (chk 8 3 1 1 4 13 (p512 [
  0xe89847a7dee09547d34ab3f4b70878a2b1a68fd2dd574916ec1c648789f2de668785889cb495a7aeb50c8393e879faa7cfc9e8b783a9e53e7e4fceb4fc662eb9,
  0xb385a2ea190b7ba745b5916d8ba16678cf19ee754c6796f1742d3a7d20e2670b4390713a5bc2d664f42128eb30735b946329112d759762ac9f163337d91593a3,
  0x21e2ecbf759ee6789e89fa9d4561478eb3dd0b4e9170bb759670b44c67bdc4c962ba93d16e67d4ea28f0
             ]) (by decide +kernel))
             (br 159
              (chk 7 5 2 2 4 12 (p512 [
  0x4c6a432d0e7498eb31c8ca43632fdf61153aed6fb699213acfd1d7075184896d908eb9ebed562c6698eba9a1a39d539cbed764e553a197711e7ea0f534362717,
  0x14b7d9ee89d4489d854914ec2961484fa5fe24c0a924fa1a435532a4b095275a9cb69d777c48b9a6d5
              ]) (by decide +kernel))
              (chk 9 4 2 2 4 19 (p512 [
  0x38a6c35598a949564299f68ca8f434f4f6ad909474b53d20e85a2f8148834ab34d12da6a2a2aaa63ed2d39cab5cd24868b94362a564b98387b4b6434745d6279,
  0xab2e4fb85a0f5116269c868e564b3ab2b11725656347aad3441e8e96a7a5342edd683d64552b289953839fa7bd1e9216e5ec2c5d8bd5bbad1521a8ba8ca1a2ea,
  0x95e47aadd7538593933e2f431694855128a1e2e4d110799d452121e93aae5a2a70f9589b53c4dbec2b49587a9eaba18639572d50c3ee5a9ec862e31759644166,
  0xa963ee0e7599e8cce47e8ab54cb996cf62f2b0f76462659a428fa2a1d76f1725552db7aacfb1f62cca4949487170f3ed564cd648797263858a430f558bd44c89,
  0x9194b4d32a6b0bec45e5b59a3cf487a0e1670f115aad3eb241c7ba434b34c999d667893d4c85b1e93552427d90b5999f191668aa1683cb68e41c34e5a8cd1c96,
  0x395351ce54f8b8599d7951f685a0e9118e1324ac2cebcab468e264c79082cd3223d57590c7a58958ac5c8a98e59907456dea9d1d632d0932f5d63ac8f2735383,
  0xad0d065556c2fb14b7b9de73b3c5d89f7d9512c4872ed135fc1ccf99e2ce86d46aaeba3ccc5c88accd275585cbac7e91f13a98b91d66395667d446995618f634,
  0x2ee96a9bee0e102af2ac4a9475351dd667c5c28ca3b4ccaaac7c3ad7daca2ea399f27292274b9738952e4914862a0e76f7592741c7dac521a988f39caa955a7a,
  0xef2da484f7cac64be856bed0b2de96a3873a4c28caf
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 139
           (chk 8 3 2 1 4 16 (p512 [
  0x12c2679015ecfcac8d217b07638ad1a6a633c85bad57214c90b33c81216e945427ca73a6d23c9378a8bf4f5695aaf45b8a250aa217aeb749073a4b54ea66074d,
  0xb61661a62242c1455310ad7a94390ad30b7d90f74890c2dde09327d5b2124242ed269c045a60221e2aef03154df64fe023ee63075e9370ef85a1aa8ba47d99f0,
  0x77a0f530c12f5f74753e624acf53a67a30c3697ac121f3134e6e11efb182e741c83b3d462a6f53ec7a8f585cde8630485a96a1c542ebd4a59d29d2633781ac42,
  0x3ca5b1505dd3e067d8ee40ec250d2156cc4176e79ca5653d4798873ae4c7969391f7314b53f071d216b0b34c4362afb21b079c9ea454993052115a90bd4e9968,
  0x17e3ec0d2b27217687116a643d8e3ecc39bb04eb0d37dc8421cbf80a42
           ]) (by decide +kernel))
           (chk 9 6 3 3 5 16 (p512 [
  0x65564ad861a2d31e4ef3dc4e98e559ee86a647ba0d661b5b160567574ad8a85ab03511e582b0ac4aaa5a5a95a3c96b589014add2202848f34b3a68e7baf66f4d,
  0xbd2c68e48501a7aac909ee242f711f0f5882bc3cf7565321ef6fa3bee86345013bc559065ab0c2b5a6eb12d2dc452b5562cd425ab3c7d8cf2de02c12aa96899d,
  0x49d7aab968b10b720e42a894220d012c5722f4b12858e4845b99e99212b1a9c3c345514869657551a9a5a5cad49688364452c74a656e49ab2589cc40ab2b5878,
  0xdf6990fb909d2bd9587d962f52f52b54501151a597b531661e4d3485621e57a3d542c7202909075448f589eeb91215ba8e6187a9f6994542b5eab3588b4d8cad,
  0x66397250b0450aaacf878ab1215bd4d0d20e60a1e69ac484af56a23c9f544839024dc5447b0424d478a9012b582bd7d9033ec486930f0efa98f541da6a390f30,
  0x9a2b5d879a6ad132559823ecb5485ee31ccf132ab2d456d45eb2d15623c9b30efa1eb091755a1d2ab2849ca1eef13303598e960cdc83863a97215e986588e929,
  0x43c9b554e741cd34eccc4c90e2fa852896a206e734d074e8b53a6bb392724e9a645533554fb55d1c1cf5321eb34ed0c9988710f07305f64cc9
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
   (br 136
    (br 140
     (br 155
      (chk 8 4 2 2 3 17 (p512 [
  0x19eea5a8881cfe6a2d42057a60a578129673051a630e2634c89b0ed68187394a7796dc5c0d1f34d36404d319e5f6027ea0b130fd4155789d0cef559034b676a3,
  0x18f734c6096654ce7bd96f034d91739cafa529ac0ccf959010cf47854a250a21d5b131672b558b7404ab33ced9dafc306ca26cab4ec53d178189b61b0489ad48,
  0x36cf0c14d60281b9ca8a3a96adc25d39859575aca8c2d434d50a13580a3d3f8996e17a52b3d1f27dd223c2b98a46cd51381b0c999136996644cd343d432ced68,
  0x34cb389cb4e90f755a161eeab42d6a40e2f350b37b83cbdcb53bd571d1579a85abde1669a7c25ed215685af455b4626ed226b0854a72f707f134ad663048f50d,
  0xf70b5
      ]) (by decide +kernel))
      (br 157
       (chk 7 3 2 2 4 14 (p512 [
  0x79d6a7868eb44e52638809db1355a8c6396a0f6c72043eada48a357a09146c356e10f3f2ccbf0b593bad5705206758a714eb33bc81b3d4f869053bd5663a169f,
  0xb16a8b93f7685ea14ab9db0b27e96c04215fa80ccd5625aef9490763c4c205d689883d4c38adab733e064d602214bb3ad56bf1da53a0274a2647c9333c46b04a,
  0xa91a555234cf1de5a93542d7a5299f291039a894a9cd1aaa04c7216a
       ]) (by decide +kernel))
       (br 133
        (chk 7 2 1 1 3 13 (p512 [
  0x2bdc33d577bc4e66226f79c913a18f711330dee748f799da68eab10f1c4879568315147c4d5315da8a9ee999a3e53ca793f5108b30ce959d7b3547c61cb68e87,
  0xef5199a730d04baf60687849ac2bd33c33d07437b896aeebd33cc30bb5ed4e268f08d7ba0e779dac716154c6791e758a9c4e6b4308f41d3dee53ddf2929e19e6,
  0x89a1e998f27b96ebd0679
        ]) (by decide +kernel))
        (br 161
         (chk 8 4 2 2 4 15 (p512 [
  0x707b2a59e2fd6e2fd3e52a3c5b97f5375d84202bd41d7695b1c45c99a7e5b89a1eb18999d64fceb2dc4e020eb4fe265b58d2b8290527eafa0267c4d0f4ad66ab,
  0xd727b28eb1473454e5ac0d2daaca48393f9aa3e13fb5a9d17206458575dc4c9b13f4c4e23dec7339491330c22e067b0cf1ecc389a0abb2669b4792795896b3ce,
  0x7a61cd52b0eb5294639e264d4eb80a1e1357e7b9033ace72dcc34ac5faece28f2cc5e9333acfd96a622ff3f4cd2d27e314adbea5b699a82cd9ef7414fd53d2b2,
  0x44c758bb3ad0b2747cae9
         ]) (by decide +kernel))
         (br 149
          (chk 7 3 2 1 3 12 (p512 [
  0x2d1eaa9a9034d6da9cc14175395a53f27eb3899274e53f5b60a87a1aab0bd30ec230ce72baa8ca606a9886c0cfd2072928e3ae533f0eb76a1b3929e9ccd60aa7,
  0x31c8b98630d8e49d39a9c4d291525e96e61861c4d9e2aaaec4d3f544bf94c0ca3c341dab
          ]) (by decide +kernel))
          (chk 9 3 2 2 5 18 (p512 [
  0x3b3c186672b45323dee69aad3639d0711ea990a8fa6aeb05ed4e068fa1a9b31c106cf7598633c67c0cc34598ef7206419a6a30c32d4c52b5ee8b94669aad3f33,
  0xfc4fd0b1343c93a7216acf2f6f2ab90e9f861a1d0610ec353bdc11abd53e7e5b9272ddd661c05562fc87a0623d0d5fb0c83874c3d0751f16b72beeb07920dee8,
  0x4759e73afca39864360e8fba461a629f93146c4c28f3181ca57617ee72ceb092958606cf47ca9ce4a9cd44759e4a5cf3f2c2a9a0680addd63dd0744c83aed8e4,
  0xc4d5620c45caf9f9deab22e45ded8f3922644d8bb090a183775a476c1c86b3ea23056933e6a434af33e7221e7bd4d0d107a8a72a3b4d13bd881c355357ce708f,
  0xf278191724f053dc40e2e83853c9e0a7bbac5e8fa8e94a6189318ae727ec347c4ea6415272028293f54c9fbdc4697b055566a17a61a3cef14aa72a68b11f5142,
  0xc8e9133dc5e8ad4759e54d3eb50f7be95d28e2687a9c7ba26a3aa687b0e7e202ab2fb612c3310bb9fa5b478ba3e0bba9cfd0fa7cd4b5aae33c4c6d6a34145a9e,
  0xd8b5bdd164a4989de9fd84678cf23d860cd4e592628508f45e528b15d9485bcfd3174889cfe0a54c74a0b7347aec5ddec98a6e0696d1c7488f5948b26e62a3d3,
  0x6f54e63131de808cf15380adeab31e2661ad72d1ee73a5a94a0a4c5295b9612ba86ba56717a82dbd013de076317749d55948449ef3154493aab2955876c9cfd5,
  0x82a9cef40457caeaa329585d60a782ca5313a5764c4758712b5913dcb3290ad2d6bb61b58c316e5fbad8f2624c6c2bb2529ba9c0ca9875d4cc72ccaba8867957,
  0x41d0f129
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 155
      (br 149
       (chk 8 3 2 2 4 14 (p512 [
  0x342d3b1cf57c987f216a38e6e92fc7c8a57496382a2c4790d7494d8297ec3266829625683eb061a9b21a82ce56e42c4d55957ccb572a29c88bc38bf84add6703,
  0xfd68c3ce74356e5acb774acc39d7e1a6e925586585094d56a2f4829cec334d4e294bd314a92b536534bd43468a1a9b589a71054a6ca9ab9d5f4eeae18ce7564d,
  0xb520a7f9176b27eb78685fa430f4cd8a2fd132ae47d54b77cb0c99a1e82899bfd2742d86779a6e91ce4e527b593f1feae1f2af33e162ac858fd68d5e1e1f27e8,
  0xc5478e61fe674dccd2b0b22e3f55e5f92e9f8ff0ff56be4bf15ecf11e679ff3f55c4c59e4e9a887db5357f94f21eff858bdbfced42cbf5b91d848c12c476a0a,
  0xd14347c9df210ad5bafc55857a3c87a6e66698ab
       ]) (by decide +kernel))
       (br 157
        (chk 8 3 2 1 4 18 (p512 [
  0x2c14cf89a8ca7a2e4c52934c9b159052529b34c5ead4b35288718cb32174314e6745d622cc2ce1b29454aaa2b3122b175b91516e814353e2dc94c1494ad54703,
  0x543dcd396ad54f85a7c578b5599d23bd013e50f699ef27055ba4a7d661e50d5e42c8a886a0d6290bfc86bb4fd69adc454fd4862e5a8ab45c55b36a98c158bfcc,
  0x8bcb5525645897e74c3cad9f23e6b2a39013e50b54cb6de44c55a167fcb52e3e487ac4e9b1876cb51f3f42c4f9bfc5ea23bcff90b4c7f9f285c5414dfe1632d4,
  0x7b8f7485f28ea2c5b1f257acc7b8a1bdcaf4186898a99226ad1a2a7ca489a871d558689d23a5594b5570f5984bbb58f0b23a2c5593a61e56458a64ad3a4a39da,
  0xf9474
        ]) (by decide +kernel))
        (br 129
         (chk 6 5 3 3 1 13 0x17ee9266849874cc869d38b187810c12cda2b093699d650985ca42d69a60a0230c892cc9727dd32726aa3cc517 (by decide +kernel))
         (br 133
          (chk 9 3 1 1 4 18 (p512 [
  0xcd15699de939eed11563b64e69ab56244c619625693ed312d49dda61aad8f390ff304cf688cf34d5a29b1d24426dee76ad4d38691349e021ee94a2aab34dd333,
  0x5a69a136f1ee76a13273c8ef39c9b34ced2dc93a5aab56ad40b2c32144f699013e566214d1558e734d1d2df7726eb2164618c362aacd17b96b156b53b4c334c2,
  0x524a8aca64a922852c3d2734c7bacda224e52a0c8793ec325293ace9e4b4d30d1899d33523b091a659a1f1f44858c3c86bdc589ee4a51d608e25bdf53611d44e,
  0x21e96adf5922687bfcfd3dc77966a9d3e52ab182808d1b39ee455a33b457a1b2921b1d558b17390159c23e1af7156af4b880b0c96a2a8eaac4aa5d8e9b1434b9,
  0x90d21b87202d14c9fa44dda5b8e95652d08377a2644d66d1226c29eeb9a250d8e9615cc33e1c44bb458a26d14264e1d30f3dca6a0327a79131de89cb54f4255a,
  0xc344689d27934e1e4b88f9d30f34d0e20cd11a2791d2d34b4acc04e62f4873a4ae1164bc3cd3638c31fa76b4e1ab322a5289696ed3454ac9fb2759b9c25d15bc,
  0x9f21ac73dc93a3f0f2522a4aaa95473e6264f8ad15aa5454f9588c374b4
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 18 (p512 [
  0xab2d4cef63e4b317f6b5582faadfaa91431ae5a848b7b0ef6970c36382cb4cf718655b44559825aab5fe3dc5910cc72df731a6558ab5eab51e20ac757ce51713,
  0x2e890d34798e3e52e8518e9c92e8710a68b169ca8d5a14799aae7ba136b1877b0a730d7a6898254450e667bdbd1e2873317cb33057e851eeab92950e661eeb7a,
  0x1a38b3f4bea916a84957b59a2971fea38c75ccd1b5ce54615e54a3c619a2a309e30ccf5198e598ce8510a875f8c734c2f99e7ca3cb5a5c4d5094783e46b2de6d,
  0xa8e51ed6d3b98bec9d6f5a4c74247e91a18e7bcfd0a54adf9bb08ff33c67e6c9fa1c53a0da2215610ec579fa96c5cc28afabf373f15ec79986790ec331c44b14,
  0x4a72a37bc345f99f271272fdee2aeff4fcc74d9cf1f29e21cb17ca12215ee2eebf3dd59808f78fc3d873309717b7d17a699e50a2bd8e4c61233d3f27e9731c47,
  0x17f8a9202bf3a4b18788a8bf58a7243642ff4d830f71425571168be0d7eff2b642a72f708ea5a8b2d48ebdd52b7a2a84ba4244e97f9617bc042c46e34e7e3145,
  0x16a8f92116e90a2cab156b
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 153
       (br 135
        (chk 7 3 2 2 4 14 (p512 [
  0x49f263cac738894ad4a1ee55a15528b0ff2574d4fcce3fd6fa196e478fd3de529b61cc422cc395a764ecd1589434add24c5913a53629a74cad3b5465241ea703,
  0xfeda53ab2588f72fcacc55271ee4dd0e02c31fa53b4c1febf8096274d6c5b98626c8763c7c73c1c1d258aaede949fe3fe7e2c4e95667659d4f18ecdd0c2c5fe8,
  0x16f1d2b6cacc5287010a9a
        ]) (by decide +kernel))
        (br 150
         (chk 9 3 2 2 4 16 (p512 [
  0x19364c6027bad5861d280d750b0b53ea62bb5b96d22731226912623a6df072da98bdd6213f31112c308758dfe7bb3d0b41c645fe85adc898cf41dee74ac5530d,
  0xfc045660e95a2627e3694a1771398a2aff3e485a270126289bdd5644d2b22a5da2c7697b073dc5ec057ec712216a8d27e623984a95abf42cb56784c576c53042,
  0xee39cc3146308b55dbfc66ebe7ba769faae2632a136ff98ad45e9133dd86a9aadd253c5bb4d3b277132ec489863a5132edfe306a67ba3c739fe44dd68aa62ab5,
  0x33d769585da56ff3acf7478ff948bd26a51b0c4ad525baec4fd865e8c32fe62a7bdd5630cf71fe83e548996e226bb3debe2ae8731263595a9a6e920e2d455aa5,
  0xdfe2acff20e7e9c43fec25e4fd55d0c55dff3b8987fa349b30c678ab61aa5ef311215da165195150e2644e5626ca1c4d619893105a2cc4dfa44d077bb1454962,
  0x50c469633f17655bf4e73acf719ea917e89889aedfa75cac585ee7ea7e226fd958eb42cd33de0ed11ce3ad6d839fa2dabb34
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 18 (p512 [
  0x4ac2b527eb3d4c2daff0eda3d862a40c2b4897f860a157780a34edae85f91251bfe3b69988769fb611da7ecc476c4c3fe635d089a1d0bae9db690d1b0df652e7,
  0xfc95aac7fcd433cb589a2b6156890c5422d5695a3f1d2ce23af93062690cd58a59cb09ff4353c8b8a334dfe3b4fdb08ff586268d08d5d9a69fe449c92bae9568,
  0x3bbfceb8f90145d0d47d3f5f22a1ff43899398f9594851f426be2ca8aac4a344ed24ad134266a22a2ad1747cfd518ff89ce4898bf6556d44efa5296b3580889b,
  0xd4455ca3b0acf3f08d2c5fe90a3b3b15d989d7298988f2024fe262b55358a42ff3aeb674854a5313958272ab5348b1b66244bfceb868bf17e23d57139385d936,
  0xc4c225fe85c348a9091d317a6aa3071d69f9f32b20e7f9da8e9133525baa6ff1fe9f9c9011feb759d079f9153aced47677310b72aea9ac5fe4d59b2eceb242b3,
  0x30e6a3163a2b4eb94
         ]) (by decide +kernel))
        )
       )
       (br 157
        (br 79
         (chk 7 4 2 1 4 13 (p512 [
  0xf9debac5cacc0c7fc7ce998b4c4b662adaea86a3e90841d6e8fc35d62aaff4351d819564351f63afc9685f8bf5bc348097eab758894d6063ae421a3154863f05,
  0x163859465bbacb31629713268868c34bd4061662a2eab3fcc722eac9d22c47f9632d2075f868ef3f47ed7cc53a5218f9153447
         ]) (by decide +kernel))
         (br 130
          (chk 8 4 2 1 4 17 (p512 [
  0x72647126cbb1625fad448b061a25644e5a5552d94b44559630d46a543d85e92d2651f46aec1ed6ed37f8eb868d30c4c4d0f3ad1a43ea72d0b375a2e7bc9d5701,
  0x12b508d1ee52bd27e40a95d27d0ff5597a1270d12e5f90e3daac68bfc22af6a6344bd3b50d0b274a1a4daad1a891fe3f6262c6061294b5febb31cab74893bb4a,
  0x592563db1cbf4891308534ac4912d5da304acada8d264b1081b4cbf58a456e1ee29da63fd36b1113689628d14e899ef5355c34468a50a576d4c294b794a35a23,
  0x2ed138fa3459a27070bd296a61663d8bd18ac451936ff11a83a3f532aef640d2d29a96e144b46a43c9aab5a92ba7ba431cb5264a31268bafc4cacc69a069b348,
  0x3f47fa06b11fa7fd4c948fd2c65b13166136ff69a271f14a40ebe252a7368a74c92d4a4a5898ff
          ]) (by decide +kernel))
          (br 91
           (chk 7 3 1 1 3 13 (p512 [
  0x99a6ff87874bfd2996ac4a69da7fabe8689590d6986b20d56bb96c844fd15329d683a06a30a37585abae027688aa5b31535fe256ff129aac344593680ad606bf,
  0x77a0f2d25b3129a98a3a40cb324498a1d363fc7d20cb31de9b969294c496c05a634e3ee90ff8fa52958ff47ebeb488695aff988d129f294c4ad10e4
           ]) (by decide +kernel))
           (br 81
            (chk 6 3 2 1 4 13 (p512 [
  0x47c94c545a9624198e22ebb5598a5f8f74fcbf3f4a94759e2c5297690775cb445e628f9322d4fd3e43d9f2b11f27fa64769fe3fd5aab899d680b4d03
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 20 (p512 [
  0x34387c97ad31a67ca0f2d8b8ad2f45695ea799e8b34446ac42c606899a717498951f28733c40a1a69a4c89ca5da3b5273441a2769ee5b131fe87cac89c5d56bf,
  0x3653ac40f6a758a6a4a5370f81ad444cb341e5a44d0394858a431316a8788b679630310a434b558b4dfe162d333c206a667c0496a9ef912d89c1c89a1a44e530,
  0x404e985a56ab26285ca441bfe1e21b0b17a52890ab48755bfc226995ec05a61de83a02832cc80a3e59a530f10f7f9df2b1011ecad7fb4c5d9a6ed4d898af421d,
  0x18a68a1b2d9090d74b4c2ee2625dee29462a02aa9d2ab4a66a1ee769ff530f64690d3fe563bc8d758b535b08f713246c347fba486913988c6aca55624044d602,
  0xb9687b9495531e63132063fd03899deb11da4295262c350e5353123e89ab47d40460e629590e4fd03476277b15549d0b40d630d0f989aa6a6a24f24347fa1f7d,
  0xcac43feaf3f0997fa7e85939256f9208ad58d54aba3a3fe7e81d7c175fe2656276a3a85cb4949da5e898a16892cd5627e8193259aecbd589ee2622e81cc43150,
  0x568391374bfc839ee689133acbb34556a7c347ca1f1758cb4859035690b3fc7fd7d2d86b063fc19c3487e0e3e3fc81ab496c366215aff0ad3e51aa53b47f8ad9,
  0x31c9933cd189ba5564acf75661e2949095948616748c789aac89ca50d5987b9d2484e9a1a52989273dd17b0aac4bc35d642c859f297113569a274aac55a87292,
  0x31656ab17a94850d3558bfe065998f3113676a265d9132264a9a2a56396719f0d4043b495344c53da2e0b4c7315322f50b33d5b132163b53f89876aee432b117,
  0x6098a9b0f64dc0c58a2e90bfcc70d185acc80982eb2562ff0ba79ef2902bb1f0b77927808e92c4c73447c9fab3
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 152
         (br 135
          (chk 6 3 2 1 4 12 (p512 [
  0xb29a5382267cae06ad9a6ff0b195a4e5acff3dd6a2dccf3fd16848eb4ae2e18b2b61895206ad2b27ee44f709ac0cf7ae97ab59f84ab0e9f2903f52ac32ce56c7,
  0xbcac7430a18b52ab694330d7
          ]) (by decide +kernel))
          (br 161
           (chk 6 2 1 1 3 11 (p512 [
  0xe2eb26caea6a7ea4f611d6958aec24fdb0ade3ae4eab27e81bfc44e6b2918e7f9de30cab405073fd6b08bb59a2c7899ee44cf74ac7bd85d72d
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 17 (p512 [
  0xee2e4fd9e22d17202b55e895b1d5634d6339899272dab2a0216aef26d9e26d172c56f0d20ea6d845697a45be5d633d7754ca98bf16b0d585d661c9cff41def2d,
  0xf0d1de7faae56b520e7c9533fd7e27eff619a63e49fbfd6227eff748c75997f30c8b98695bfc594ea958fdadd848bd4c3aa56c712b7f9fab7a02ab0ff5dee22,
  0x9fe872cda73f167114b39f95d7385f22cff5fcd451dceaa886b9d5558a3f3989881ca5533fc94aba3be7e9c917a9a4ee72124fd0994aa677a0ed3049e8ee781a,
  0x2fe4d67899d72755d5423b695557639c2deaabb5ee4e575738b9034a4ae95539d6234ce79ac9c84a0e2ba9acfdcf172aa7bc7dd61d7032aa86c9c57cbd15661,
  0xc959095fb1c30dfe73aa739898eb44c899df0323eff28e569fee70ed849033fe9a575659aafc84d3e523f4ff2fc3b4c343966117474fe123e5537e8ff39e7313,
  0xae8e316a62af0d11f53b9ce626e71d63ad6e24eeb3be5649d2b20675b9d0724ebfb085fcadfe30cff63927116bf0c373af6424c35748b5fd8455d3f2c58653bf,
  0xf95595d4e5feb11fa93a7e3f4ffad957b6afe561d72b22e7598a83a5640d2bb4a7f5915f40e4eab9d69a8c35667ebfa995d5a462a3a84886d953593d1c3ad6f5,
  0x7fa073f9ada449e1a7f9614fcff5a517b58ed47c7ca3e83a066455f93cfc9391749e1b397583a99f0327eeb27ea7929434b657d2759d644693f57e1a4d4ef948,
  0x74cac93a2e7f8ff2b6c8a1cb39fc4cae91d3b5670bb81ad717a38619db1315dada076754ceb2dd0716e75c5e7e2f48aafc89a0f3f54cef2a739958eb40d1354c,
  0x1d3532022fce9a9c9c83a2e29f233f47c43529759de
           ]) (by decide +kernel))
          )
         )
         (br 154
          (chk 9 4 2 1 4 18 (p512 [
  0x890b166e72d4a8cb55b1311a2c55b6db09273fd0f3f4a98f7133ac33cbd20ada589135b47fc5cb5b0ab47fba57e2ecc31ff5b1798195593a72b68ff96c4d8b2b,
  0xdf2d748f93fcaae0c96ba49687139cd3226ab13568bcac4849ce82a1e1feb156a3a4165ad1b6896ba5832b4938aa34d5aa70e956877ba5235b17a969fe818a56,
  0xb5858c318e7fc14e7121879770b24274b4ea63ddd71f1664d9053fd4a5a87b11a8ea9ca9d6cca28e849fa426b68d3bd2daa8a99ff05153ae8c769c4cef1fead9,
  0x13f89c5ec23dd0324230cff969cf1362818ef7414ff96c4c55c5d0b74d0c07b50ede7bd6c5d95b93a727bca482b1e26187134844868643a530f252e709f69a52,
  0x616818ab42d17808e74b56516d67986405ce8292d9fb446a65b552529088b1d4e768afe263dce74045b65a574d11feab2fcb5568f7195555b602485cf1322703,
  0xaaf428ca948adb2d6290945c4fe42ff24f0b13f45c8b489532a3271ff5552adb2d0f95b6125b62e5aafcb0909939a2b6a5a8bb9d5b1302ecc74a642c190f7bb4,
  0x3880a135b16268868bad0169d1e2e20a969054b73b731222956a5f94e8bc04c498129602d12ba8b896c5d5d17aa5748a568d867e3e5174fd6d2b6b6c74be891a,
  0xb61875581c9d0b45c3dea29091d485a28095b11e30d7f5328e59aa65faacc718614abd1868d828cf96ba47eacebfb44a99562d4a72ad5319ee9b097e54da35f9,
  0x1563dc47956992d6
          ]) (by decide +kernel))
          (br 156
           (chk 9 3 2 1 4 18 (p512 [
  0x798e86a7ed3216699de564a51687fc3562b50d17ea52869f27faae263bc458c757a7f132558a2c5290b52ceb645d2a136b5554ab81177adaba7d0864dd660b2b,
  0xb4c0ca4ab7f90341c83a0640ebf0d27e53a3e77ab5a621b591a286ab36d9687fdb4ed2d4ef20e7c9ded39089730cab2a686d652a3fd532f440eba96a1a7fb9c7,
  0x58c360b1327ea78b6ac4a3c4d21b992753eaa406be42cfd949fe2b73f44d4712755e16216a594d54ada535f69c7c8594e21b039497510d20d64a5a982db68695,
  0x8d12245922e5a4356d4862ead5595b4fd5545cbca2f4325a69a7eaaab6344ada18b473a5a1cf733452d86ac56a27e55d4c5db1c528b263cb433e4e4b56a69877,
  0x17bac65a574d130cff14693a06345d6e72067fb4e524053f27f55344ab9d624ec52cd014287fc3562e71fe5e9163fcbd2cd8e4fcff58cb469868ac4f731e5290,
  0xe85848616d11ff07315017388f2ae0b431869f9feb4a8e33d213fd4354d17151ad957a9c9dce2a7172f43ae8618668d0d2e3fda77727e2f4a54bb1c2b5fe5bcd,
  0xcb995a76e0440cef20a5b5947562414859de81ac4819de82a15a63b58e4355d16b29e0a69a14c780876d54344edad8ed346a6eb40e0f270b7306a681c5c58a0,
  0xb72c4e725a73c1d0153d211daa9a4211db59d6a7aab0d81a033f08582a169690b2dcc34
           ]) (by decide +kernel))
           (br 149
            (chk 9 4 3 2 4 17 (p512 [
  0xf8d389a4e73ace7e31cff10f33e168b87ec3ce7414a6c5da274861c3d3f7fa547e90f4b443e42c1ab4e985bbc73a1e56a9c53ab254ce72d52d908c35fb1686ab,
  0x86a1a1eff17e8e8ff96c4d8f3f0ef76873a26bdbbe16868bf44dfa44e0a1edfe25a82bfc77b4c4b50fa6ab690b0c144677f9a6939de43d26a712d2bf5790c4ca,
  0x415ce8798a90868c3ce74852a416b6c3242aa95d234adabaa6ade0abb29a62536aaa3a2550543d861876554686b544c25d9144d862b4e95a8c3a3cb5fe30c829,
  0xb2a8f2747c75c860a8e9faa7868acc0d0920a39c829a658a9e070d167819de565a687ab44a8bf468a75ab1467a3e819dee99489514f0543cd194d4754e77a6c,
  0x439ddf2118690cb58b4310534e06839de44d073f4c396aa220b5b3f50322625606cf1d68985d98ae733d32a7a4cada8e67bb4819134b51ec325a1da93839fab7,
  0xa4150f3ad1d484858bb3ad0fa6aa28ea3ea629a7694f55414e9242ef948935b43a61e8ea52a8c0cc37f8ff1a2599870f2ce4989330cd14b8ff5fcb58e21e73a5,
  0xb90d4b51782d4c908eb8489377868b9cb134c575ceef21a82b3c33cb7afad60653dfb2929a7e929738c5a8bfc4162676a2e778c37fb1c528eb42cef968bf39d5,
  0x40e0a5fd3467962939225f9fa41d4d20a83d66420cf81c4cbf49e3a41c2560eb33f4c396c34969550ef96a3d7a868eb8
            ]) (by decide +kernel))
            (chk 9 5 3 2 4 17 (p512 [
  0x860b1320a5b95510567956779ff2d8997e2fb0581ba517a18ababa18727b58d3415095d862d56871308d536127bbae3e584d13acef0b5568ef969fae73a61729,
  0xab33e4e84c1449e0a49ceb3feaa48527adafc2e6cf2fe1a1a28495b615cd56b395724eb363eb6e789a9e40c3ae5a1fe5fdad09344ed568b54b58a24f2d25a93d,
  0xaba1c84b9aaa778c11dcefad8ac97382d84219362d45d9367eb9cfa24f0557eb2314b72fce73ad2212669c149b39d63b3cfe068b8c52b47fd745451a698b111e,
  0x2d155344c356e1a30c435862ed55afab6d31567f8ff5cd5b698c32f58b2d105345072de1a25a69c4cb755bae7e4b55b12f0b3ac899557ca5a828a6ac24bbbe16,
  0xe54d9359aacaaa0242ce70b2ad30ec23145f8b36b55d3f7f8655b4b6b44e9202829167f9da59558e93b47ba7eff23d625756b3448b1de9f966ab1febf63d0e27,
  0xb6c208b2660a85947012bea9a3a77ba556eba19270f6bb56c3d976c31223adeeb1132768bb6188297f5b8ba3c52aaaff2aac70d13b6be8b8bd3b4a9b0c8bbfd0,
  0x3d0721a15647d4cb393a2ebb9f8b382ed87438eb955a85aac447b0d2e3ad5b344c31deb355c3463c061631c63bbd072c433ddef7136689de41d0b1765bc05552,
  0x75072aa83a3abb1ce689d220e77d4d6747e9aeb4551321e82a3a2aab0a0b4d47480aadd661a27430b11632755567404f741e1a0acd6e0a7790d2aab0d4e03274,
  0x15f4
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 131
     (br 139
      (br 149
       (chk 8 3 1 1 5 16 (p512 [
  0xb39cf969cc4b491f33c7dbfec633cffb39153e45896f0d31d8b17686b3eb224cbb5eceb9d8cfa983fd727f47c49a3c75aa6b6adc58576698bb4b572b6b1ebf39,
  0xccb425b6131e0a67c542fcd3a8c242bd2652ce7998e72a25baa75f47dd64b4f97d87397ab9212a892b5322699a75a73d1d639d2d0ed5fc34ff5d8af9f72d638f,
  0x1a6bf3e45355999a764ee2622cd30a13edfeb0a1a93a591d435522dcb0b4ca9748fb7
       ]) (by decide +kernel))
       (br 152
        (chk 8 3 2 2 5 16 (p512 [
  0x21f67c99e73c0ea67fd0c3590620d1e1ac831fd3e306a3528d35e852a273316da9a86fb2276b286ed458c514a7fbecbd44d195d84fe72fb454932268caee76c7,
  0xfcd31febb7c8b517e5b5f2711fe6096a83076aed623e5fe436a6954688f11eed274ff3e54a34c69976f925aeda692d17276c545dc845dc657afb0bd5c97173a3,
  0xb147499bb572266ed39cd38687ca8ea6cb5fe464a8a5aff564476328f89aec7fa1a8984f5d6899134ebb476af6325849fc35cf3b2a29095913f5fc65da7f8a9c,
  0xd33051d13d27a96d4496add72ed5344f93abd05fccda60bf7fccc4659ea3ade5c93b03b5896bb44eaf5d624e9e8b2da8c8
        ]) (by decide +kernel))
        (br 157
         (chk 8 4 2 2 3 15 (p512 [
  0xad2cb1a7e8aabc585199ca96eb2ec8c9f286ccd46232bf1633f1faff89cb45898f8597e4b4c3a96a790b8ed4482ce57614a5eaeca38c88356c9cdcc8b455f6c7,
  0xe50d226ff0bb67d9ca9dfe663e5198f9f64cc8ca2b1f75cf44fcbbb0ae64fceb15e9fd8d26176e72c50b9989327242ceb49977054ce1a2c2bb7f9051724190d4,
  0xf28aa674d10b1da7faee1a80886b3cb92a643bb48eaf6321731d172578eb51bb45d9faa9ac2a573874d4ce73e54d5093f3ad0d829f73922b590e7a89f2b4a2a2,
  0x73a16ed206a5828edb3f40c8c96a82a74a5ae6a6176a32c61b1d20a869
         ]) (by decide +kernel))
         (br 161
          (chk 6 3 1 1 3 11 (p512 [
  0x644d032bd6a8593d73876cf633330e79993389cfc8ea66638485ce5a96244e0ab931d7623abd0b95d9470529685ad5173929a4eaa21cf51456fa456729eaa6fb,
  0x315032063b57
          ]) (by decide +kernel))
          (br 156
           (chk 9 4 2 2 5 19 (p512 [
  0x6bb4a6af4e75accc8c96913a5ec64679feb5172e78e8bd232a5b4ca8ad2b5093a5aa6e79e84e9ce5ec642767ea3a973d8293d2b239cbd5c8b16399e7fd2e5b13,
  0xa318c934fcfd724f54d2cf1da993f2be9fc755347bac4657a698b15c8b98fc0c51a7a5e93d2f4f9564b0a1b69465a6564485d651a065dcf5157391f0a5aed0b8,
  0xfa3ee9a1f6d39e94631c2bdd24f696d38ed4c47d2db687ddb68e29b6d0ed8fd8cfb9f91f3b52a47cb9d8cfb27a8c89357e5a3b4e72f63f4b1265e89323e63588,
  0x34cff24c589f2a327e8e3469a2db4d4153d27a82a9b4b90bec53552c992dac8c73ff225660224c52ae50d5d849d2d1953d4d51d3d18a9eade8cc85f73f085d86,
  0x8b95b4f9b0869abccfac8e70a5509124a9162561a39c52add3ad30a934e962764293a785bd6122ca55b976d316369a96b0a4e8f0b19562d6d058c2d5ea7d6696,
  0x47d61434ff1f2c71fe3e58f912b3012428e90d57a3ebb29e1bc5f49a2c0b757d35a65b48fadf718c
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 17 (p512 [
  0x50bf315f23157aff1a662a32316b69d7d8ed564f93ec908e94856252d6b7cb4c90a1a2dce76991e5b546eb1627c8b9484f5436675b0ff39cb1a8a429fc4e5b3d,
  0x9c5c97b191192ddda4269ab514a2dcbb7c880be5155e85cb9c9daca32d39991316e16e5e8b98ebfc62dfef96985e9f2d3899d74b1d617b532e5a662b9d19908a,
  0x4fac8d38982ee3351536661d6b73fcbd1474cd72638e7629332e56f2111376a3b191f6f996cfc7389d066b139da65acb98184ab4ea6152ed2f45e9fa84a2a62b,
  0xb4d852d699215ad357a29b2d7c9032b62f5d27ccb44b4f5a59ce2feb689c86b33317d474f5a5882db5f63ac294f97d9d6314b55ed84b7d3e9a315612dcd31a7,
  0xcd385ab63b43fced5d9a7513e5f615982c352175d1ca9a163f756738b0acf5151e5a8a91f33cb11ff155e55b2fc3acbf52c3ad4b21b08cfadcb4748b18ada69a,
  0x6163b0abcbb858932ed613a5a64150b3a61b59159cfa3e146b6c7ccfd7d7247bac768de2c2bb28dfe46443a8ceb47873ae499578bd2b23d1febb63c4c8c886ae,
  0xff2e589674434e9b6919768fb7cdac47d1969c74d1d7c5ccd3b69d25c88cd8dda2dd1934ee22eebf612c67ca425e47fd85a62e55b7dd342c293b9ac
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 157
       (br 99
        (chk 6 2 1 1 4 12 (p512 [
  0x6ff04b51dafa1eed199768ed86a3abb49cac3793e7f8ed47d667dc2c3150b43d277d815d26bf42d7733085c551d5890b3e666b5c4c42d261270b216bb44d7b19,
  0x51c5451a9
        ]) (by decide +kernel))
        (br 142
         (chk 8 3 2 1 4 13 (p512 [
  0x229e68c149e97e87bb487b3d270d0bf769133ae327ca0a3b49f2dcf940d026ac59a92e74145a8b7265ce82ce4f72721654913a8d73c0e1a3b4e740c9f2dd72a3,
  0xed98acc40d9e8291a8b4e882ac52e4ac6340c81a0c859db4956d362fc83414cf1370b10b688cf5aacd3e5f45f29e9edfc41d6c2eea243d83493a44156a73ce53,
  0x4b85a5689a06812923b65aa5a323b4af49ce91ce24cb17696b132a72b1da5ba1e8b598589270b127a19838b5d9472ee06b90b74190b21ecf39d1640c68905588,
  0xeb42d132565d57eed53c859da33d0b8ca1ed11167cc0c768a8c14b5535
         ]) (by decide +kernel))
         (chk 9 3 2 2 4 18 (p512 [
  0x3a268127e2f4e715293998bf9388527eb3898b707659d2ca37594b44c8547d274e5029d7685aadc2e526fb47e0a47caf44d2d1554e97233d2d899d2bd4161719,
  0xc93a898294de5d8868fb9c9ea660b45f1beca3a8f6932ca45a72b709128dd6146b92dcb32ed26679490c2a924467ad51b0d13657946234b95d8717593d8f8b99,
  0x57c2c7f8a95cce4c54b4f9998739febf182548a31fec1af97a5ca87153e50f988b2b04bf1a2ed272a489f8594a5e8ed82ae485a0a24c7ca7e729d93bec9e8fb5,
  0xabf294b176a8cd12d6268fa562f4fd0ed7ec7d0f266a5c557244c769f2bf43d3a25a5ab9c2568d2d5ceed86cc4858b96098a86a1e0eb49a070d17f0f959f23fc,
  0x65e97eeb13982a964550b5ca86bb76c9c7ea1e3fc7fa96aca02bf42d0f09fd25015db9e2a2ecff3b4f98f85dafd0b3e50f93ccc296b77697a4b4bda7f3302151,
  0x32b05dc149ebb4935ae2642ced1625a92625dda5ec4d4f0b37396276b170f5c9393fd0b27287c161b2d05ccb56a3ac5ca568ab44bd17642cbb41966b5829f212,
  0xed2d4839cd2c13246c35da1db0d85bad0521a2aeed545159e8a8c356a0b376c35130b92d61a89c167
         ]) (by decide +kernel))
        )
       )
       (br 153
        (chk 9 5 2 2 6 19 (p512 [
  0xedceff4352d1162a5435d9d6bf0712a4462a57e5b8a92dd0b50ae42fc42a8c2fd3e9b7d8bf39d4b2e577191f6434b95362a85cac5f919116bf5d8bb51c4ddb47,
  0xf6739a6bd890af74d528eb39cfb5ec54535ff2b858e713f4d946d342c812029d7c9392fc22e171515b691fa4ac5ea2dfe42d3b55899535952d456323ec4fd762,
  0x5365b1510e1154593649d957b194fc2ca68bd458e617a8b1633f698bd2969ca6e42959215ed2b1153ed4b4d121a4adabd5d96f3fd4b4343e8a7d354a406b3551,
  0x10e0cf41d957b1917a2ecb12f64267e56b54d82c49386bec4e55350d4b1627c98a5ed550d7d89d3fdce29a9b5656796c841f9da306b9304ea439495e88f3adce,
  0xf44d215ccb6b21dc699bcb28a52c5a6931a65fd26af0d33e5267da3c47c658e0b55ee96ff4351939d9e14d90bfc8f22a564c1588994548f5288f3150e2b57afb,
  0x6af4f949c275fe4b5f32116ae924222ca5c85276981328b7fc865b4d4ac7690115e933ae4252e4e95d4d6e404534b957c847daaabe9da59458b4d7273c548996,
  0x4cee959190bd8ca4ce74ac7392749c86a639c1da5693398ed2f444d1ee74590d29e47a1c2b5febd1137fbe43a51609345bfcaf9094b938ff95d35764648c9fa9,
  0x42868a6a72d316a0c59d5257a4f96249a6d0d7d9db5344c314e740d2728ea64044fbeca32ee9a2ee2de9a57a9e29a414ae725dc85132a72769898a3eff96be43,
  0x243652351f698932651f23515969155faec8a8a5a7a5952d24e42d350d4a4848a917652357afb0a198b154e4463ba5a49a7c4d94d9895509f4d29b6529a5ece6,
  0xb92d51f1362ef4b8aa7a52d3990af4295169f845d96428fadcb5921
        ]) (by decide +kernel))
        (br 149
         (chk 9 3 2 1 4 16 (p512 [
  0xb60c49ac623e7c1f07e4f049dcd835d93644d394252158c9bafa3e97a58b11dab1a7296a16931f743127136381dab782a5a8494d415f64b50589aec9b50e7eff,
  0xf8524d6b725cb19a65baeca49ce2f56a3f4f94c8b54aacced2c62cd767698e9b8f859b4473d4ca9c359f0b0739fe4257d659c94d9e93d21321498afc7449a267,
  0x1d414aaa1e73a0a47531b69c4b5a5513a98b1b9cbf1da82882bb52ab340e1acf1ce7d9493ed3982b065e9054e4bd28f0d2e56a58e861ced13ec58a8f0d126c7c,
  0x1330386953292524b3a9c25f221abf4fc75c74f921abb769390d32e6929c8b38f93a90d8413321689da9cc348fa1ab582adc3b5090e3135d909818e7414ed4e9,
  0x33f693051665490d769215297b1d5c9210b547d13b08d3869599cc1490890a4d5b2361aa4c753a3e487a6286bf451da6759367d94b7cc845ca427ca2739a9b9c,
  0x242d34b4fb226869157d949485a30528e272769f35f2bce2b193f415471218e8b582a72710b582a62950b59cd6e1a4345668650e727e8b696ad
         ]) (by decide +kernel))
         (br 147
          (chk 7 3 2 1 3 13 (p512 [
  0xc55e47b4ccf29a2f4d32cc69aa75521a8ea654d82d3c56ceb4060a486aa556cab51553acbb868b93465aed2b6aa87b14ad324e9a34d6130669d3d5bacbee730b,
  0x1a3acf17254c9d56df25e85dbe6060b5ad972a5dadd6435194e450d7f1d76adc3e51d8f99e3eccf2f43ed6224dda5357ac70b13dcb3a68fb5eae44cc369231c2,
  0x14b2321cd6b0540c829768
          ]) (by decide +kernel))
          (br 152
           (chk 8 3 2 2 3 16 (p512 [
  0xefb1575d9d651c4b5fe176ff49bf41ed7e689625d9d68da591954cff13954e3aeb176a3c4e7e22d59172bb5ac54e3aeb3ecb09fe10abf8ea7eacc56862763eed,
  0xeccf1ce3fd9eb8d2d3f8e8bb2c43fd762a7872ea68d7d6b1febda5a7f1d5aa122a64ed1df31316a4e98ea9873c4df27fd0c57e7eeb17a24cbda9a863fd4d7ca1,
  0x58af66391d2f6a617b1d53e7e43bfcf90a99ce5cd2cbb21e6793a5eaa6b517286a2e3b0315f2
           ]) (by decide +kernel))
           (br 156
            (chk 8 3 2 2 4 19 (p512 [
  0x2a42b954c8cc75d654cf9818a3c5485a0b217d89b31cfb7fd0c588fd31cb954e3a474e77f90b1fe819d625e863fca954d03207434ff0e3fda31d0ff8ecb56b13,
  0x35538ec0ca4a3229aff3b51909d738a9ac4a9a6dfe58d531cec534df3219fbec39cb8d3c8e96ab29db055c88ea42af3dd3a4151dac882c74f7a98ed6390b2168,
  0x2dcb16989f2cd6aa7d343fd61699362793e435674718e1725798f4b59bb63f0b1da54d498e8e7908d11a2e73b43b4bd85ae63e0d17396ea9c75059fbac1a267c,
  0x8ea32b517b31c3463a7b7fc7c748a89ee86c157b39e9e2c54b5a94f16b4b14f5860aa5b9e4221c8297b8ed3d2d8a868c75da404b6d3cd123aed8c92d1a6e92cc,
  0x2653a1635f21d4d90bfc12668bfd598ed3ca6aa6a390539d493454f
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 19 (p512 [
  0x349f5a9dab911925e8669b1e3a264b5344c70ed7f973510ed7f8b931d5e23d9f652ca2f55131c2957263d96de679ff438988f1a20e7b7a1ad13ed734731eb30b,
  0xbb76cfe5b1304ddaced0e787b8b2a31e0a2ec7fb4d432ce8e51c3ae9ab2ae4c70ffa3a8686ad4fb909633ac2edfe86d1d4b8a9631db478c8a1d256748490a9a5,
  0xb9968a3bfd0f464292a8b9d2d82a9b217d85fbe607430a8c75a67c85db0eff0c54ec267a17651bfc7eae4525217f96667c7447d64c7202679fe1ceb98e98f430,
  0x449d4dce54469936546a7050932ed8954da74d18e4baca3a96f2ec93a6a0abd7f96f24d4d56c49a0a7fb9c7fa7df3217dcfc19f53434b98ec0c909da82851dda,
  0x982a8ea790d2e63ae71fef99085ca1ab7115b5bfc57d473fd6b828d18eb9c31e9ef99686764276c750514b82a3b2d7584d9a7475350f4644da3226d4b5444dd6,
  0xaba8e5ea9a2bea3c15a231e9e22a7ec1484bfe7a4b439e1b1d75c7cfb29e06b1644ba942b52652932b768893a7bfc54d5
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 161
      (br 139
       (br 91
        (chk 7 3 2 2 5 14 (p512 [
  0xa8b04fafc2f57e9b9d282a2c7f99ea381cec878a9c3d8657a4f2b2568ca429d9152948ea570527694c855e52ce999aac23e0a4656da5919998a341606425debb,
  0x69ea47c5f65c9329d470311ec99723f847c153343d2949c2c3d5372029bc3c80a128ead53181887a97336188e8f5678bd9888ed2ca352c0c94b0e3226f0330e0,
  0x10f12953a3ab
        ]) (by decide +kernel))
        (br 156
         (chk 9 5 3 2 6 18 (p512 [
  0xdd354add34b22a559d33f578c1bec61cac50aae4e27ab92a65ca3cb492b9e972fd5d85dbf49b9ff014c88a9826513460e327f9d31d2968ecdc76c8481ced4705,
  0xa5471919e8f90b30d5f19e769fe7cd2d3f8e9f62da609d37d2171d8a85fcaf2c4c789986ab28d634fd032a2fbaecdc14e9ec742699e53cd60633f0b4dc5ca6e4,
  0x2b15a68a7a9aa56ff7d93f5647d8ab4a66b211fe60c742ed46ed5ad2c23d9e619ce859f62ee9fc75fa39cbd5697140dd23ee424d5da2ecfb11a54e3a76a9c61b,
  0xc05213f6a642c5da17832c2a74ae52e73a449a06404f940e262ad862bca724ca35d8ed2b43b6c3292533d3f473a53351829f93d27d865853d76a9c2ed1e7795f,
  0x96d7e89e9837d13151a34b12862b3f1624fada8ac0c5a9424851d608fb9f899a8d1315abd29d563e5211f69aa429d9354ecbb53b06a32b4999de7da3efdb085e,
  0x272ea9ab1c4a5daaf0ad3b4c18ac84a78c1ae95d619da7ec9cbe85d946f93b54e7f850a0331ae9299a
         ]) (by decide +kernel))
         (br 152
          (chk 8 4 3 2 5 15 (p512 [
  0xeb05f65a56b0a320dfe5f93f371267f95a9d17a8aa3a589feb99dc0c479565293f7684f5e876a53534d63254c84ae53526b29738a9a52c323a94b9c81c6582bb,
  0xc5295eb042f487a4f4d4553d22b297d9633fcf595b0ce90f93a50a548e92328b56e662b64e2fc305f699a3293a258f1319e33e1e39cf92525a9a375252535295,
  0x53a6e3e5162c5270f18e56ca73e442a2b75518a34988d24d533f1ce5ec9c93aba7fa9a243592
          ]) (by decide +kernel))
          (chk 9 5 2 2 4 18 (p512 [
  0xb1467d97f039b8c547455890b05673e5f69587ebee073d352be8b93b521b0cd5ce6443b6e2b08b5ba9037496960cd5510c181a1689c7452e067e96793cf63329,
  0x4a9f8a57a9617ecd46087cc9cc3182fda5927484b53f4c153e7e49cbd81cf5f630c3be96579159fbec42cfb47535a5952b522a54a2674a663d5862ff3331e16a,
  0x9dd4e7b190bd3d6068f881b225597626959764853f206c1121679daad5a85e99d2356956d84316c22347fad27c9da90d84a8bd455ad55b4d0c36295a295eafd1,
  0x31d82749533a485a97375d51d2a6b4cee0a2e246a44d11a2a52c263dd42f4e73d6d22e54b9fb044ce1681ba66a5dce930505908fd5dd692077d3a4c12e28f951,
  0x90b43cef3d5d20bb3193e45a6a17693d8d3f558ed2853a2c5722eea6fb15658aa62ac933a6170f10b67ad49aa2a89cdd5b211719f89dc749fa6ebf44dfa54d77,
  0x3226c71777f98f337493726e5f96b1307fd2c82abcc74de26ab15abb1cefb9fcd4665152d69a73a3a43c7ac758e43c44e7e93a3aa7a99139b8fb0ff375353d5e,
  0xf73d5684cdf3615651d206e917e5d9f6ad51c547dab633c511768d5194239ca5ddc5088d73a8d051870f60901604ad4561222a425474b13e5f9628a9464054b0,
  0x3f60a47d4cb96082a53b2d917034add247ca5c4c6d4aca5c0d5b3d12a828a72edf25897a4ad332e67a8e85caad0330dd243c74a3f032ecb09fe9bbec7fa1e4ad,
  0x39e9687a0a43d2bbcd4487bd42fc7fd2d377ab0485887c2c44cc39b98f3349c77caeb2e92023bcbf1f280c9d3bb09fe2765dc163e2eea65a50995913405334ac,
  0x17142d59142f912b
          ]) (by decide +kernel))
         )
        )
       )
       (br 130
        (br 156
         (chk 9 4 2 1 4 17 (p512 [
  0xa4b99492d47582a389894a3a9ec4d032be94a3ac12de2a455039dbfc53cb2c6527b08fb42d190fb8a8b985e45824c87ec2d273add29091542d4f243275b9ff2b,
  0x32c121667bf429d9e166a752dce5ad86a38990b7b91349c90a4f8316b51e5a76c55f64650b24e9f10b51e32b781cdc2acfb40ca8ac2475827ea6b4b2a64f63a3,
  0x5cc64a8c75825885d9d69719e7598719475d24651d9088ec64e917274c0d6f272422e4cf8c8993b4284c18cc748ed661633d274b433ebab2c644a52d2e6c2146,
  0xa16b5948e9554b0983199ac0c172c185bdc8c8e93ec608ce8e5a69e1ce51d5e8cd5e260bf194a606485ef3b19e9f8ac9f661d847ca862629e3a1c52920473ae4,
  0x55f4f09aa3aaf8c9f62d5d34719e61a8e1865ab3d7723260b2275d1cb3a8ee78e8a3254e9949614f43ef1ebbcfe5b1319e20e2642d4b1cf135c889ae4e919e8e,
  0x1190fd3a5728095720c953ec7496e60ae490c0
         ]) (by decide +kernel))
         (br 127
          (chk 7 4 2 2 5 13 (p512 [
  0xb14f151da8ecfd47130ab968fd25b3f54d2e27e9e9574b5ad4656c8aab69345b0c6899515d68943915b98252e3e8789ab44c127f1d47d872b22644d2da5a56fb,
  0x13d4d4f614a8a94e6352d4f4dc7c8e91d2fd1616a5ea342665afd55894a77032ac9692d4dd1dc2a7b4
          ]) (by decide +kernel))
          (br 91
           (chk 8 4 2 2 5 16 (p512 [
  0xf0bf8cc0e4e8fcec50a16526323ae4e103193a53d4e8af558c8a431d3b44749d4f606a79484e89d0d88eb233f2fcba57ce70342d4f24e61c7d724f52d47e1f2b,
  0x6719b5a8e3a5015a9da47521615614c8a888fc397f29119759269d1d6b923b471a2e7819872725a808a7ca442977014b44f95f198590b16a5fc650f818b29fc9,
  0x32be3e22e9f0b0b15c94d51c5cc7e172d23a23ccf0fe4559e8b2cc47e3a8ac3c749d680abc9f85885c7ceb2a294ac7192eeb6ab273d2e0640587371614049f9,
  0x4731ab58c8426bea3ae49b2ec5d936426be5f8b326e97298fa1f030a596b
           ]) (by decide +kernel))
           (br 81
            (chk 7 2 1 1 3 12 (p512 [
  0xf1311a2d47dcfe522d4a752c9f8f9354a427e3ef9232e77e89f74c0c969761cf133a44fc66067ba3f3b0c130c8b1faa3aad3b39e262272d484fd7d91947e0737,
  0x3a652674809d32d9f929545ce1d27eae49d09d9fb3d4739e3
            ]) (by decide +kernel))
            (br 76
             (chk 7 2 1 1 3 15 (p512 [
  0x4252a4ac5d24ac3290294a1695a4e87ba5a2609293a67a4b4c14f6a31d1ce4f9d22f4b091396a3ac13a66e39c56e16e91fa60a565230d3b1f1f63291d9490321,
  0x4dce90fd4f51e589d22c5561faab23e6b131a2589832b0fd4e95643cfd3a65b27103749a227474a4eaf23e2684ca
             ]) (by decide +kernel))
             (chk 9 5 2 2 4 19 (p512 [
  0xf9d8cf49d2d879691a519645492c2f9217299594717a2f4b551e2735216898a52fe9243e9a9da7b1d1353f4bb24e272d15e5fa9ea3a7f2919e51d0f85cadd2ab,
  0x32e99b8c126cc38f8c4902529724ed3733dfa275d31913585b1674c7c9d9278fc76069f2aea5a167d8a8c4e5a9ea6a42e5251d534b44f6128cbed1d93889a9aa,
  0x5299e3ea4d3a12743d1922d4e43d1359b3c85916c340e6ee912d206428e9358c935749fa2e44fe32fd17247a3a464b574bacc39390114796bec90c9c7dbf457a,
  0x52747202859633b5c858b44bd12a5d1f48b12f4f0b553e1642d2647d867311f618c3858afa7ae44560675a1624e9e8194845a12bd0715e916a78facf11d58916,
  0xe76cee322044e9722ed2443d1e4ea525ccf494a76bea3aae94f3dea249d1f4ee7b1952bf495a3aa687eb3c934ae6a40ceb9e8934d5270b130e570b25621681af,
  0x7e52bd95860a7efb2cd1f226459764db3c2cc5d95a26c30a74092217a619da712053a22d82305428d14f28f277d8cf2f47387e4797abf52e0651e26931cea7a3,
  0xfa762af499a86191e50c4cfb227513e65a14284ae48f2763a21630e3f614f44f4b98fa12959491339cfb0c6bd9b8bb0a77c9da84a4c28982b0b0c619824aca44,
  0xbd08d94b9c67bae331d1666795126b5925aa58091325290b9eaa5c8952d4a712742c8b5ca9487a7e7bcd5862f55d17aaea94b947633370c33e6c25c89d30ce78,
  0x40c840c35cc4d0b9697a958b369e7a294b92272d234bd8fca4204b35e9539e8a761881468514a48d2528152849986e75cc644a51f4ada239c89284b99e9290e2,
  0x151089cf52d93a169a93d95842d1380cb53da9a3c2965a8f8858c72d49d86b930a8094d5865a
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 140
         (chk 9 4 2 1 4 20 (p512 [
  0xa9c4e63a80880a8cad53c4c559fa6094794a6a2bd4efb738d14749ac851318289bee160932ae1e51977132264ad274853d44d5a9c946fb22a89c2c96adddb3b,
  0x5593a3f3d738fb11af70ba7389abdd035e8fb40c7ba26cf52ab4b70b530dea5ea6681a3ae985ca47e9538189ec9d133f6524ac5c8cf94a028fa56d120640d469,
  0xa7818ab4ad274c42947b27556ad7d875916bf0b28fa66a3a8c41cf56e26cfd262fb3ac7eb042e5f65d9da7eab51f0b3c75555d53581a3ea32063ed8313157819,
  0xceb81a3e9d227372ac9fb0c26ab981b9c9fa66ed1d681c25471d04d93145a7ec303a5674b2a6eb67c4dee7aa2a146711a223d7695ab45dbf42b4e24e88b7e966,
  0xe1e4ba1499a629fa73711a48131d564b5310ed559873f15747498cf09576fd42e262a65cc0ced0b9819d6bf166c19e82acc19cc2d093f452cbb67c4dd240c2d,
  0xf28e2f4c37bb06265c4b8ce5552fe44d562f50930e6f3574c2c30616849fa819039890f4ac73c0c39e0687b0454e061730373986285dab75f8cf116a599e0b43,
  0xc8fb0892d6265da565d52121e9fd4df627dee0f71367ab66a5bbb49baaa9688abb45e94a3b4f2ad14ac1908bfcd5933ac33cc34dceb9ab04ed7b82eaacaf0f6c,
  0x5291aeb4e6265fb0489982819334fc55972ad7da8c5d97b090f796855977136784de27516053d1eea78f29edc5955284cd27559667bc4c84aec99bed5a24efb9,
  0x1eca3bec5597abf0
         ]) (by decide +kernel))
         (br 142
          (br 155
           (chk 7 3 1 1 4 14 (p512 [
  0x4b061693986b3242a99f22e63a62b4985cec0b931c6d55966fd3b662909323fceb608ab1ce33cfd55bfc55a625cbb4a33ada23e41db312ccf95599efd30d7f13,
  0x5d7cd4ced8790f8f9ceeb1ea7e9565b85aa528fa6cc12ad6215e8b20c970835b97a44972ab748e90b13a69294a725bbd4ed61c2c7ca3e0fd68ba43be1276ac47,
  0x5fa2d3f16e5fa130f212e72e24ca7ee90ae9
           ]) (by decide +kernel))
           (chk 9 4 3 2 4 17 (p512 [
  0x3908894a5972fc5c94a4c88f2ac312674e9a899bfccf3445c932ed44acafd0c3344cf1a2a8aaca17e99760ce62626a6792687bf49f9319996b2259789bfdd32d,
  0x7655ccc8193344d1f2069ea3e7ba591355936ff51b9c2634b3d42fe972b7f8eb3061e5ad293d6163fc47e1628dfe87adc7f98e28cc7a5b056242c6352b85adca,
  0x5bd2c2e47f972b581afd21988a7294af2ccf914b61ab62e5667b1733b132eb42e264f4c12524e529778eb1ec94ce6270323f091defd15f81cec4c6066192947d,
  0xd7a898d1454c15f96a85ae6074b2523fd29958f93bd2b4a47cb067a2525c9fa60c0c5b9ff1f5f8b343d2b908ff40cb3a14c12de948b94a4bb3ad822525ec0cf9,
  0x5514c48b14e1e5264d9623d56eff16f53d9e162ff1ea95a522f906b70bd7fbf526116ffb5afc42cff94884a7f1f2532b09b0bece995ff315b8b5bfd0b9cad42d,
  0x5adc7a8bf4fa6aa327e75c256a316b7bf44591259c98a6a54a75569ebfc315f27f8d5a76636b1fe099ddd6b448c72eedf315949facb357eafc28d82b542e2652,
  0x4698a9d5e55660c4c5fc0dfe1869dc4d8f311090e92dd5145ccdfe938565d261a3f3305baadea8f982eb1825b8d175967318782c5865fbfc85885a2dfe3fdda9,
  0x81dad5b3ad0b478a4bfd72c127a9389b30d0b8fab22670b778eb3d4c390adc3cab22adfa909154853385a127fba45b8eb1fb03679862dc3a5d6cf30d565c8ab0,
  0x345496143e4cfa4b0b3b13f9a8ff33d0999afc2c61661889a165757d8e3e47accdfe30e7a226
           ]) (by decide +kernel))
          )
          (br 144
           (chk 9 5 2 2 5 18 (p512 [
  0x50ba345830fa592b2c535738e71723be527ca945c8cf779f33512e5cd1c9a8971cd2b7ba3e679d64a5de3edf2ad1de172732ed472c529b1ada252bb9dade5b0b,
  0xa2c19a8959f34d2c4bd18e176935895525c795e85726c9724ca15294f0e649c3d33558f753c4d5ee999de7313a934fab5f62c42bcc194a6b4f0ab2e66aaca52b,
  0xd3351d64e95614262b04ab898ab3ad330b960cd42272d4f5825bcee027789eb05593b52d54d3b4d5f62eceb84b9c63a9a29f4da98a145463bb4d12d6765556d1,
  0x93713efb53d4296ab5397ccec2127dc3c26a6e4999e2e9ef132273327df21569ba97132ec84a1eb576937082f9294cf8a8759869b90f9697ef960889bee7244d,
  0x83ecc189b0c7da9c7b9f7331f62ec2546212a696d95c3d335bbe426e1e89a2a454899deab94a8e3bd0f5b8fb9cbb48989ec3d154dd392ddda808a13dd4f4b47d,
  0x96c4c1170f4b6a6948f54a59e4b68e2f56d25acf9b9374553e2fc75abf0f27ccf51c5299ea3c54555395599f1356
           ]) (by decide +kernel))
           (br 138
            (chk 9 3 2 2 5 16 (p512 [
  0x94d87b052a4cd293bc4cd62a5ab463933a4a6b0fac852ae4c534496a8428ebb2bd3b7d9424cd9e22ccf0ef58b0250a3c5b55ab62615687d35594a5354add30b,
  0x770f4a4554da95a664ce724a5359b9615244ddf74b969816461ead1619687abed5ac1588b13e43d55687ccc43f16b0cac345f61ccb324d57291864a5497d8cf5,
  0x9766f1313f2c6a49269fcccc34edf628e26c10ed4b5f61f62c66f61518bea5afb60ce4b708ba59a284c0dff2915a6085c93efb28496a52ad2dec268895cb4a4a,
  0x3b12b49c60b0c56986ab4ec0e63dab55661bb5f60bf2aced5698af9898bd11376aac75adcc3848a6a3cb74dd3b33e064d4ef64d3f2cea5cdd3b0bf2e8ab8fe4b,
  0xf599889bc3cef3fd6e3fd374ac9ba56ab9cbb4518ab44d8e1029f2ae6e30689ab56d31abd116688b1609f735098d76269ecb51f7f92d1317da1e195f2ad2dddb,
  0xbbec519f65e91614655cd66f13568235625ed952d056ccdf7359c8bf0bf8fc0cab5bbfc44ec263855c4e6e26e93aae124ddfe4ad557d8fb256286263fe933528,
  0xbd1c87a262b5562beadb08fb47cc39bcd49985fcceca2969ba1e5fccc5254b585f72da690330d5b2069b9a849a6d6b1ecbf26251d3529a9ac253199899e0d679,
  0x1273ec5bcad879f6ab10f61b1c6190224eeb5ba07370bd4ac89ab4a37d89398689bed8e2cefb40c7da5b659
            ]) (by decide +kernel))
            (br 147
             (chk 7 3 1 1 2 14 (p512 [
  0x9d1cab27ac17d8ab3f47dc2473c7e6e31f133f54da5a5af928e4f6529693739d290ab89ab6129c96eed076bacc3a989bdacc798a7b0f05b9fa4b5f276cf61f3b,
  0x1130add553d84b9c84889ca6fa15d4995d8
             ]) (by decide +kernel))
             (br 149
              (chk 7 2 1 1 4 16 (p512 [
  0xa9f34f14f7dcec7e9ee609eb35988bf4b53126a534a4cd5fef563c3c3e66a4a4b543e0643d833a6171f1f2544ff16268cd456cc50b879530b75f9327eca63f09,
  0xf71f2609fb331fb3939ca697e40caf949a9e05f23f54f3d47ca9285aad5d29e3f569527223a582ff1d2a8ae65a0469825be0d874b3a430dfa7a93655d9c7
              ]) (by decide +kernel))
              (chk 9 5 2 2 8 18 (p512 [
  0x9085ae69335425291fe2e458702f99a90994ab44ace5da54c73b3ebb43c7c94b09ba5afe52a4a7280c0c7ca5a5dccd6e3e45f9ef634f43f653511465dce6771f,
  0x2494a123fc645f329a5afd2d2a70f109213134cdf27eb9e7a4a489861c4d8e2f57226b1326dff2d216a39295a94750cdc1473580a527eb9e724f42f49f5c94b4,
  0x9a26e7a90b7fd35537c8e9a38eb3a50343cb121642c5fc0d36ff21644d013de1e9697ef910f4ccf989962569fa5fb9e6a644e744d030ad81ad65239cb53f6124,
  0x1ce65d0b3fc244b92e883616096174cd45181c6a280d9468ac244bb616af8c73dd39266b0a72ff3b66a3fc5daa2ed15176a16cf9dbf52989cb48585c9fecac2e,
  0x6f91f6ed1513d4a98593131cb9619f2598cf3fcf956bdc7d9fa262ad7f9da60afc989517a85aa9ef56458276ac47e91e7f8fd3fcb99dcf44ee7ab73a61e3a50b,
  0x1efb550ff4e696a39eeabcf43e666aaa7aed14b9e8ed3456b093a653130ad7f9ee31471544528611c52a33cf24ccc72ed62ad2ddea4cdde1ea80bfc598c33053,
  0xf48196a68b3e763fcf7564999539aa76fb19e55cdc999359b875af4bf2edf213575a66e78485cd7cff4dd59a5ab5da266a4a9698ab44e55a05dec2ff55d5b391,
  0x498bd67ab47fa8e544ff9b9faa5ce5f22bb351862fc9ea6aa756be49e8632f4b59ac25ce43d011760531ed130f4e556f927a2fdf2e714e7ba72b11397ca025aa,
  0x2b5eab51665b8957eb9c224d28099e52cb556cfb529014d4b55957a5894b2a791030aacbf44a345d94aca9eea10fb5e96243d3754cff14e7da67655599143d4b,
  0x3d51663ccd093bc7a9fb391ee53d862965d926b115524d62953dcfd56861a9efd608255f260ab452bf66612af9304fd9cbec5347fa9e3acc39bba4fb
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
      (br 156
       (br 130
        (br 149
         (chk 8 4 2 1 4 16 (p512 [
  0x3c34a14667e8590d42c57ae50362c4650daf99e43606a79394d4ec5cabd2724e26d669e42c53a170321645b0e6e42c49a9d3730e2e304b92c4509172145dfeb7,
  0xfce953ccf55a84b1b1e22cab30cd3a78e958d9e0b975ba62a7694d67c306b275d7ccf9ec5c59d1e1c455a85fa9ba7e4f62e304b118258a6e1a90bfc8ca1a2e45,
  0x3b2ae33ed6698698b2bd5f4d572234b5214a5574b98cb045ca321b53f44c85a7a8cabd5f40bf4a6a1b2122a8ca1633d1942e6e639722e5193e5fa53dd25898f4,
  0x2074f2262fa6a52a2a8591342d3b2ad355aac4b3a1626f0b44d1642c735a915604e99e89342d
         ]) (by decide +kernel))
         (br 155
          (chk 8 4 2 1 5 16 (p512 [
  0x2758529670b49ca3a17035b8b718501485865ec9b1725763b0b0aa5c94aeb14a46aba5ca3b136086794a5ba06eb16633dcf1308b96b6f33e26ab226c33dd4719,
  0x64651fc1fdd329518ff2f4b333c5599f27475fb130c318261d7e1a7ea2a85885accfb0acc2d7b60b0c4f61ab793a2f030811a48b5591739e0615659af45eb1dd,
  0x5f2de1a5c896c3475a2a90a2f5f7d9faa325a42e4e4b5273292d4485c99eeb2b2a394b5118727b98a71cefb21625cc7529fec315e3acc3a89fe8b0ceb3608ff5,
  0xeaf0d608b30732cd5f7316727584575165aca5d22b6a6c9c5a93e49d013e4de52b042c2e94fadcf761c2c4864e45ea2485514d92d49e16fb08b966e985bf4609,
  0xb5acc73957530b0ba51a5bc5cf721a49d0159859c9c7b8ca26
          ]) (by decide +kernel))
          (br 80
           (chk 8 4 3 2 3 13 (p512 [
  0x7a7eab3fc2ccb58ca16cf232c131c328c18c962b90cf2ae32609333d8e8529723ed753d3f463aae4e146b122428cfd49a4e85aac7fa2e55b3ca988a58cf65b13,
  0xecf42e6ba2ac5cc0ce73dca7a8e5ca930b1d6559ce7ba8c5b9d655cee3a2de425fcb0adccf1534787d5cbac49976fb16e47aae4f190ca5dece13b5d8ca2a2c45,
  0x4e8adad4999392752e2e96c2c93a5a5c9faa4880c5d2156d4940d46fb0c17d8fb96a028a9278
           ]) (by decide +kernel))
           (br 140
            (chk 8 4 2 1 5 14 (p512 [
  0x7c9db08eb5cc0d6f272a221689af4b931d0d6091d1771744c8ea42ab519da7e8a3aaea7c2c9fa062e54f60c756e54cb90b960b9ced2acaaace2e5d673ade4f3b,
  0x6ab960c74a78b52dd7d2f4c18bc84678a3cfccf2eec244cd3102bb45dd210267a9c8d27c42ae45dc7431c5e5ca42a5608c08de23dce5cb05d644ccf55829ed62,
  0x7d2aaa5a998e5cb04594a32dd0b4e96a22e85a9eab39c899cea314f8badc2f4bb9f9d65a94b40d6f51408a3a2f7f22ea710d4294a24d0353226c711764513429,
  0x45d7aa514a44d17be8a54696176a8c529
            ]) (by decide +kernel))
            (chk 9 3 2 2 4 17 (p512 [
  0x5b85434beab286996c245c49d1ce73b9675c8869a461ae51233d8f172e7aab0429cb940bf64e474588b18ea8e20652d327e4a547295592e64ec10b993bf67b13,
  0x175787711b1767d2d5b162809d25f4bbd9d5b9a9fb3f1821f50d0fa6522559b085866a7ecfeb73b9683f9676f56caf22f3f14a4eb3c1b4af47a1a4ea245794e2,
  0xa8a6a2e5fe51ee6650e73fda69a9dd460e93bac474c2c28d47b9d463a5cc2e5593296b51d3bb3cd62e0cb610eea8c75fa42d675bc8b8d33f460d85fe1d2b094b,
  0x420d7675972b7819f7278686992da5a4eeb1fa969fe3054efb40c54cb949dd681ba5018b8fb4762b3d26a9d85329cd3a395d5f50d0bda3cd50b6093234d352e4,
  0xc587025cb049909334e1661adc5c986698a9ae6ebb3c74585d6655824c87d2e56f2d1f6699d6a386c5c2dcd30b7608b958c74a6966768c31664f8b530cc6c126,
  0x7d3c7c8c0be47b2953e30d662c2429569957d2175c056f2722ab49824845f66aa31ce478cf3f8f969916305354855f0b2fb4b16fc2874b4d0b9acee0233c67ba,
  0x6acf14e3db0e3a30c499874f1735509f2cd8630d6a0a69b52a5cb0e069d9d62c50353c35d2555fa16ae93b4328ee1dcb12e5a659bac589821077f2e4ef031826,
  0x2d54f86adca78add3cf786ca5158585d982255370d818bfd3cf755d5b1825253644c0e3b3b2a663a4253c3bac267e061a2bf6739d721034ecebc0c34b9aa8771,
  0xa7c74fd4b5153a4fb0c2e059534d59185b5ab2b1d9c4da9e5254669951137675bc761b3f0b7908934a4b72252d8694f5846998f2921b2d11aa8b05f64050d29e,
  0x14f16a2ce1ab70b956d6e
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 139
         (br 81
          (chk 9 4 3 2 4 18 (p512 [
  0xc659e3ac7fa1b1548469d4d193f51d7688abfc8c9f6ed4365a545034047da0656901486c2b7cd45abb51d14a4cd76fd7395d47434d2d639ce5d98b3147df33b,
  0x4ca8cc51d738b7262e72d66e186f9455f62b29ba26fb2d51f9495333e323a5134644e8554693258d848fca4ff9ac0ca59f64353244ca7bed699a91d4044d6068,
  0x73e744f5fe57eac5b67a89c8473c7ca6bee024dce72eceb0c757da62b4bb7d8bb73a347f976498bb589ce6788ebacbb5ba845d93d7dcb662f9172629a2a9a024,
  0x90a6a8c8bb345732e45c9774b21a94d1dda4b51977bac44e52908eb2ee3e2844a8fec33f41fdf6999fa89aec44a42d32dc5bb067a234a112661c4d1f628af226,
  0x434d867fbf4ef0ff436964c6d6ab39e3a30c8e84491f6d6190173a947fb04a5a027eb3e6a1379e9df1d3ec50c856216aff39c2d5fecf23aa89f6a594c4c94a2a,
  0xfa8eed988c32be73a34c711a40ac496a42996088d2d4fd4fc45cb5211632912a549fa80cf4949fa90cdc17c8b51eb290a03311ce9ac654afb1017ea422965dcf,
  0x1f6798298a2ae73fd7640452da6ff61ccc619ce51d3d769352aceda692d4d442a5a50ac494912e7162c31622c4c59495a44a6a8d8a82fb0d4d1121122fe4d519,
  0x252b58ed4d51252bfc7ea2a52b9c4854b4f452d73ab47dfe405ce296cf1
          ]) (by decide +kernel))
          (br 97
           (chk 7 3 1 1 3 14 (p512 [
  0xbec86c2d2b14b80a5ae95a8a713c872c443bf5ce0e97ec7474cd6328f20642cbb8f8b922d631f4c5c0d0b4062a275f240e6247e56317334ad034056a40e32b7,
  0x12324fd53898f943894c2ca726267aadd21fe74a948729cb160855bfd0342c5452742d4a5894e8cb0726671a229ca694a8321a80a3453a5632bf4ab7d9d24d48,
  0x2ae7e679f31321c859f63ecbe7f9f2c
           ]) (by decide +kernel))
           (br 129
            (chk 7 3 2 1 3 13 (p512 [
  0x60b97d9069342c8c9d22e662eb0fd3a67a8b479fe9f10e809d28f91d8c894ba51fa5adc759f6182fb3ad1e42cafbac7f96a8ca2d6e1d28ca2c859168cadd3f37,
  0x70de69a169314ea9bec5e9ce23e5ebf45ca62e7173195d874af4d353873ca4b929df66715324c60beca59f68b539762f4e74f57118274cd6328f09d2e5061cdf,
  0x2e498b4d192545c8c13a5063f5a6a
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 18 (p512 [
  0x5b4cef099c2ca1779a653469ac5217cbac74850be5d634d572b9b8871f2eb21a8fc2c4f5f27fac486cec5d96a559a685cae5a3b4868eb2f5d290c2cfd40632b7,
  0xfc909014f5f27fa948aa7a4aa4242e1a3fe62b17db0447e164adfe57ca5a7685c34eb202e90ff456971f276af9d7312be859fb2b6994b21c6ae668f8e9454f98,
  0x7ca5ab89a2c52a2688f962cf49f94a33e9a9ac049e8d131dfe859cea17ea64899de7c8cf9b9150a162a4f3d17701162ef738b15a8639730b4763225290b9c953,
  0x47dd351a51d3d11ee72bb37508bd2ecc759ca9cf65b3156be49e81daeb225f677c36b2b68a7bed3752c535f759908a14844a4ff5dcf455b454a2043fe7e67b44,
  0xf9122673a858a39c8aa5ab11ce22b617da3f7f14a739564f455976e75899c49a5296a3c8987ec4d1fbf87daacaf33d2d4dc62b1cce3ed1347a849e889a669bac,
  0xb0ff98a352d2d6479ce2f5352ac8d7f90d3ec4691ebb21a7f9fdde3bd354ad3b4b4389dea185c546791aa68346cebb31e2b2921667c855ab111f44cce4791f23,
  0xda43ae4c72563ec874991999aec294ed689430b5688b24dd225a5096abb23b311fa7d9ff3f0fe6796a5798ea58983449245bb4a542cef3a5d68f0ab2d6167f8b,
  0x8aca51a44c195fe8cc84fd1db51243315e84ad4c5cb9c50bf4908bb44d1a3f6a634d3eff121769fa33c5eb1c7eca4cf0b52ab4559f6216a533d2a2ed3f2950e1,
  0xc4ca8902871fea142a9419c93859d631dfe67ba442aa29885f2d49f4a90b24ccf27e4222414d57332163ad769343867344fd07e8714c1d255b68d33553444d76,
  0xed2ac954f4466264a97acf0ce2553d18ae77d88527da73f2a23ece780a3244e7a2a71339d425444aa27014648997667cf47fa86d646440a0267
            ]) (by decide +kernel))
           )
          )
         )
         (br 140
          (chk 9 3 2 2 4 16 (p512 [
  0xe4cf22dcf032269f9038e9da3dd038fb0d4614a5994f5e96a2faab61c2cc7748a53d44097ab0a3cc70bd63b0cb911a4ee26b3a1690b9c6797a2f58e5cc758335,
  0x1d39d3acf217015e877a3f0b1473ae162d5f61d70b5bc84fd0e77da8ddb3b1665a8715e90b3448f18e692e5da0bb47739132048d2665dbec5cbb4f53dd1d053a,
  0x5dd033dd9e73c4d4643451bdca510d16699b0ca273d7c23d2e3788142e06bd60c74778ef47d273f4a3aff13679ce27cfd22681b3d46102608e981c2cfd1fa1d3,
  0x97b0b3f44c5eec374a0613ae99e85b4aba3cfc27489989a2cf1333450b3dd9e51c9fbdd0b61ba6260ab7b9cf3311ab495326d5f3190d23d9e2e5cf0328e819ee,
  0xdee297154c5f7334dd1f2063beaa96903406ba1d3474dd2144d6a3a4ef3dc74a0521b89471d65e956f716fb2a8f212ca22b6554ceb90adddb0b2621de604d167,
  0x26
          ]) (by decide +kernel))
          (br 137
           (br 148
            (chk 8 3 2 1 5 16 (p512 [
  0xed845adde9a8ad15da62d76f99856d2e3e2b5359dd5477a6ae92a3377fa8c2d4fb3e4c59090d3e56222d2d3ed1d1fe7db4cf91f2c5518b539d1d3e457b15833d,
  0x65533ac7fa8e7cd44555f675c9c73a8eb314ec59bb0467a6e7c9a6345de33e0651df64551d1f677c347dae48a962ad2073b2aa3ebe5ce1dc55cd34854b56a1a3,
  0xfb544d107dd56437d5749bcb54aad26a62a162b447972629a28ec0d0b0d161bfdce4351514e42d874b31c57616a521ab17d8cf6a4b92c43bdf668c551d968fb5,
  0x8ed2c819d68acdccf095869ff2d0a5bedce749557f961b490324e7bcb537678779ce81a65663ecb17c8e733c585557d8d353ac485b462a4cc55bec67cdcb5908,
  0x26a819a6
            ]) (by decide +kernel))
            (chk 9 3 2 2 5 16 (p512 [
  0xa59d5f521476663ad338fcd5ce484908ad8acd498a7e62931575f6f94748eb3c564f99890d4d6422be3a2ad0d678f93fe3ee703ee7e7ea2b357f8ff73cb676a3,
  0xfecf19e7b8cba2b8b54d4b47dff2d9a87c8af33e9618cb933e661d69933e6e614ef3e5571d2063044793acf7c91d18dfe23aff55d1c485f3531fe3fd21a38ff5,
  0x7f979969ee3fd6a28e7fdb467bf4d19baae3a1f6c324c8e9427da645a48d2868e8733c34cc58eaac6795661a43537c87ca025a9f6c354c559337d8fb2d696ff1,
  0xc0d6a0bd26586ff738c35b467b44d316b285566899e34566fd1fe68b066e206c59ec745a62aa9951314eb1fe3fd32d31857f9ee75cdc4c9a633ee633da32d0a1,
  0xc142ff5ace72e48f809df2d24e7fa7640be583350a3dcd3b186262d17f8d19f87747d2dfa4c463b447f986d32a268a7eab2844fc891fb73619a2e9112c196862,
  0xa484fd7f9f2454638aaacadaaabe4bfa66ff3f5f6484d32b4cf5a833e4e8fbf44fcfd74a5656a2aff968fb40d6f3fc2858a59be5ce48480847b0dfea997290b9,
  0xf5f35316b1ff555eab252d2b7c84c55d56be48598e20d82b17d8ff5750d5a99e3fc555ff154343fd1659b05ce2f4cf3bc264b55ebfc7fa1a2e582e796cec47df,
  0x4851681bfe6e216329567fc55275750d2b25e959ae9379eb05cf471fa9084cbf5215e8779f70d5882d65a73a5690af5fe4dcc518b3d555212429ea56c115d55b,
  0x24efd24ef91a6485274ad33568c760ac4969562bccf599169992d95cdeb30b1fe3f4b29faff3e456a636969885a1ab124e98be5f617a8f95659c2ccf1a61f331,
  0xab34cbb99f377e8ad90a2a156fd242fb34df2404f7
            ]) (by decide +kernel))
           )
           (br 149
            (chk 8 3 1 1 4 16 (p512 [
  0x34d158b9c3d69e739deab137859da73bec858bd73b06522bea795663acf612e52930485ba66a4c463a163ed0386a52b148485ba43e5f673b04739da96ade7715,
  0x116e679da2430b698ff0d394c2cf94d5ce4365b1f0ad589821d33726e3a5212ae47a78c72e55e5129eb2a6e2c5d23a56eab242bd1622c66e96b3e1653cf93b44,
  0xb172ca952ff58873becafbfd312c4a6a9f0b0b12d5feb7768b1126ed42c2de16d32062628d56b9c7bcb6770d0ed7d9ce26652d76ff5baae0f6fb16660b9e172,
  0xf7564e91377495a1d28d5a5fa7c95558ca47b868aacb57f89bab27bd3c615d27d96b2dc7b3ed56ff216749d67bb3c2dd02e7948ac95a7db9ca6a066788d4b5ef,
  0x4b9267d92d3f556
            ]) (by decide +kernel))
            (br 147
             (chk 8 3 2 1 3 16 (p512 [
  0x29691f2b2738f65dc351d12969942e98183e5a673c2d1f56c80aae6640c81a4280b9d2d9d8992d4d35853121681ba50108129d333b61b3d2664066e69c85d6b7,
  0x16e79492d8e82f4b15986f75c2c8e96290b9c80b3c7da06254f785b0e6ec114d2c61616a2d501619425ec2c8eb3e6e4765ae907b2cda67ea02182e7908a53e56,
  0xa4be4559d6ed9b9eb0b1ee2c61a988b133cf9162e794c0c968fb345014b430d3740a5a68bdca185a3e4367a73bf51d1f2819210c790bed2d858c38687dc2d032,
  0x2764fac5897da6eed1477db9c738ab7b90d39c63ac49095553d634d7d9f24863e2ac69bec
             ]) (by decide +kernel))
             (br 143
              (chk 9 4 2 1 4 18 (p512 [
  0x6d7c2c4bda5c2d1d10b4355a7ea3aed1667f84fbfeaaafadda63ac2e459ade1a4362ab1202859829a933210ef7f89f699d73313e7ea023e5d65ecbb99a8dcf3b,
  0x6f4b2eda61a69b2ed420b1136a37f9d6d30b7699867584f81ad63a2ecc35566a3adf2077aecc351bfc56d473573ccc76859c35298590b8ea02253751293dd2c8,
  0x630997cdb476c765b0b099519d685921121859d6ed1d71da395d3b51d7c915484a39a85ba430b1fa7f8fd3be1642dd74b949a34053f61b9c206c3a598b1864f9,
  0xeb755cabaa6523a5d62a25ba34b5a3d2c589da3ac973d47e2c5325e88eac4e994cdda634c3451d2d69a7cd2c74a6ab116a68a8e9ac854234c6989f31ed621d6f,
  0x27b163034d5a6a10b74c9662664220659c35219497a2ddda808b78e82de068ed2ce92ae4bb0ca8ace6e2b4eb4d4529da75ac4749015bc90d5c90adceda68d115,
  0xb4b14d455012651d12a56d5c07e80b0cb5a693294a8c144f64faddfe57c55e962ec2326d5a4a56eff81b4c869f27691d40d013b56a69bac8ea6e7c8f97588ea0,
  0x94c35317f93f0be5baa63
              ]) (by decide +kernel))
              (br 144
               (chk 8 5 2 2 5 17 (p512 [
  0xfc997d1da0faedbec35a73f16e56d473ea024a4f92c45aab4bd26280adc992b64d852a2c9f6989b2d4e72ad46c30c586bde661cebf861c34ed39e2b2954df737,
  0xff59f267594c53e16629de33b06fe1da94a6aff18aab16255c354614d305fe859cf0d0ad264c17f94f85ad43e4812c5fe73856dbe16a19dbec2854f85bdc28ce,
  0x988fa56ebe436aab7698a31debb30c2ee631d73ccca7a020cf99b0b4f21b5b5a8ef2cceb3fd3340480b05ce1578095a74b4cef1dee7aac2c7f98273a163b50b0,
  0x1f57d262a694dbec348eaa69a9dec298b53d3561a024a50d3bc4a8fa9ea1a49d7c8ad5498a7a7a8b186ab4
               ]) (by decide +kernel))
               (br 148
                (chk 9 5 3 3 5 19 (p512 [
  0x616e61abaff3e4fb21a55e9616f0d45562564ff51b9c3fc7f98b0b34e1ab581cdc6995d3edce678a5a8cc18e8e917240cfbafb45811f64fdfe67ac4c14766f3d,
  0x812c4c3559830b7b9151c442da2953dc5598e7cac485bf430c6198af939e2aa30b18aa1a4550b618b173b05f60ef9996aae8d12ccd32d5d239d830b22a60bedd,
  0x96d2da60c17fad4e71ea4b9f221c973fc9545b4c5c666698614a8ff43951344f9a9883778ef58aac748e97a9f2c312e545fa7caccac92a3bd62c78587e85e98e,
  0xc956997151983152b6a7c2e7653c9aa9a616ab1511f0d15553ced3e4e78aa8cfd0ad5362a86b06662b44ed73554ef5191f0d3e606fb2961ea2d4761471547552,
  0x22c2b1554625a1456cea3738ad67cee067b869bfcf716eab95769d3cac959739a75d1a6a996681ad61640ceb058a8d6b2ddfed33de670d04b926585473f30431,
  0x13b47420d3b69c2cf71625b9fa518c3ad74b22a73b4ccf29628dce678cf58d845ab1
                ]) (by decide +kernel))
                (chk 9 5 3 2 5 22 (p512 [
  0xd1670ed1a6bd2dcc1588ed51cc50d7fa16e71529aa160957fa66d3638f96289a9da58bfc699369a858bfd4799b1d033154642c295fe7cccd31162e760bee7715,
  0xc142dff1d10d3ee96b38fb98834d0f4b4c5675bbb66e1de69c74534fb7fa07379f82c6627a93151a029abfd0b3a416251cc5013d5fe819038eadceb0fa76a172,
  0xe79987c8f9a6bec68962596db0b2067d9fe1fe5194692b88a4d354759df21f681c2ce73e562304ef5ecccb2cc418660a2c9f16699bbdd239c588a14c4b151b4c,
  0x88094257e6aff15615ab15085f769f347518a31427cd1c28c2d82fb40c81a1642cfb2627da7aff1f6ab5687fd2cb13ed3d608809f7350a62edf74710398c7546,
  0xa1a53d4d2c2b951cc717261ad75f11eb59df4b2c41949f619633d29a50a7a58a6aad26258a9686adca59a29ed54568b186c2ceb27a9a8eba38ff4d5475599385,
  0x58b36997ae92662cd6e4dac47b966c18595b27d470b1345562d5826396f0b54c3a662689825a9623a61628d0b7bccc86b9d86136344f5748f760c2dd7371d296,
  0x19ee34ce785ccc18667a8d52758b1a3aca13298931a5867c36e6a373898ac5a73f4b4b48ef58867c34b154cd3819ef3b1f27e96e2c44c4f999a8ea3a582dcb35,
  0x14b39c53d4698ab614f3be62a321a294f951cf5a60bb3bd4731738b714e5cd5c28e62e78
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
       (br 91
        (br 149
         (br 130
          (chk 8 4 2 2 4 20 (p512 [
  0xf1873726d03ac8e225b614dc47a3e8ec0c9bbac85a0661c3c509655763a8fa5affa48b6ab30d28424c9b29d7687bfcb913aeb908b31cc932ecab26e9945df34d,
  0xb9f245c60b1630e6e1ce9227f498fc0c4dc3dd2183294dc4a606738c13e4e71f25309187177e9033f4879768ecfccf7fcf4207159ba1a969154b57258485ae50,
  0xf42c3e986acae5d30d18647d1da48a4c0e765265a4fca48c35c93b292972d7ebfc4650b94aaa2ce5a2ced621f0b253037e93b42eae40d0b20685ba47361cdc9,
  0x90d8414a912c419e8d68ac25889c631d71d2f4fd74834c732ce1e75976e9ad83f53b8cc0d0f53840ec2b3204a529e61962e93ac52b05732916d2e6062b3272b3,
  0x3f45994a475d3492935910f74cb48b92d1898cbf692172c13a54b4feaa
          ]) (by decide +kernel))
          (chk 9 4 2 2 4 16 (p512 [
  0x8c2e663e449a6f4d2d487a3a9b942a6d2c9b849ca54d26cf2584ef5a942e909bbf6524de1a84a3e9d8a92854d8e886cdd3103f468eb494dafc3d6529bac606ff,
  0x8845d2c98afc498f22994b908a92d67b4d619092428b850bf54da5cb4e75d80ff0fa69d2c39f88badaa4cb4e705fc3ce745976594ad8be9bd356ac310f7491d5,
  0xf927a7cbf4e9698a5d350b1f2749fad32167ec6421f4d758ef59e16a1172bf498f9126999a6e952cbf55858cb4d33f5764dd1f13d2fdfa7ac3d871724249a5a5,
  0x53da490f53bf40ed325fb06524f52118b2942d5614b24eb125abf486a6c1959b58c561c3ce70bca674d8aa1303142569830b9bbe43a4c63d5333bce93988aa62,
  0x54d9d90d13734e2a86d351d8587ed5c8aa33372e4b1a7684bbca6c7dd3032121a74d4251e8590f1594f61f2d4c51d27b09a98629e4a8a2a81afcf534c8593131,
  0x32c4878a6a1f338aa4e164ddd6ef22a43c5fb1ea3a7b317e9622c56321e869eb4d6789eb054d1a6b11faa6afc29ccfa6c345f85eafdfa58ae63a474a3976e73f,
  0xb9379496910fae977294250d7e90d43c61cdc87bb5294256253e430b0fd949295b4fd3b496c861643486afc76cf5cf1f0fd848b52ece743c87915465474ddd27,
  0xb513194a9a7497e7aa130f2a6a4852b4cc39
          ]) (by decide +kernel))
         )
         (br 153
          (chk 9 5 3 3 5 21 (p512 [
  0xc81a16564879fe51a6f15177214b69a43c30cf2aab148ea1ea126e6988bb4cc37fa4e818d3314ad30e1e27b17486034d9889b2ec534c34dc3c6293d5db9e3ef9,
  0x998785950a1d8252cd30eb9bbbd2d43c5a84dc3cd38aab27f8d38494f4363ae923a26e1ac1588ef20214b0196d554b10169ba51916a73a02a78c386a32c190c2,
  0xe925afd4392d11d45556779373743429e9dca5df19679194745aa3b0d534fd2021df298c9294356a22ceb2bca19bba4545d25348cba56aac819e06405169b25a,
  0xd3474eae12ada4e81bac949fa1df292f43bcbd8ca945c887bbd4b1522a40ceb3bcff94ab24657b371428a9d686a331d74884a52ef404a4877c56523be324657a,
  0x5455fe264a528cbf6794b4645e632fd4de2e8b41829e974d3f42d57a5294d2862a879554c53753460a629dafc84ad6524c48fd2e3aff4dc0c2f4b11ac698d335,
  0xd619d30f21a8aa3a4554b4365a4b496a7afd8b84b6974d21a96c748eb9e3eef07e8ff1ba1e33ca14651727e8ba8e765b2528baec2a6c15d896e713b475fa1faa,
  0x3498c7447662fd05f4053d27afd699d24550d4765a73aed56ff1595297e23b3d2fc8b1fa808bf45a0c475297fd6e9a22d3f23ac12c6a50bf458bda96ff3b5374,
  0x455168314b22d6a8aa6d8647d0d26243642a4a02344ad5867a8fb4c4f66273946fd2027eb0498ba48aa2e749298691d5363e5350da4890d36032d5d851ddc51a,
  0xa626ba59694b54b47e761a250cc50945d0d4fc9896dfa22a4c5ce455315ec931dda64751524eb66b13a344e94054a39d82305018aa2c9f8c68b8b610a74a42a5,
  0x13d52cc32ec9ea42234ae95331405164c452
          ]) (by decide +kernel))
          (br 147
           (chk 9 3 2 2 5 18 (p512 [
  0xd4b5297e8932fc8790b2797eb320c1a2bf4987f2846f13e9929d665d858a4ccf41e2c9eaaa85a2eaf8abc65592ae7eca60b670c2a9a73b44a75987f75cde073b,
  0x598d63d926eb538eb4a49d43532264835a90b5dc1421a932e5d68590b7a8d380c5dd21a63a502a59570b16742d4b21b5125b6174a4305082c854986bb69a1eb1,
  0x8fabeaacfc53abea3ba5763e4e72e659bac419d258aee62858c108fb7aae616e6a9ca49496a53bae6f0310549966243013d6160b59492180c2c4551d85813a7f,
  0x20aab9b905a3bf48295753447a0c7e9f2a68b541a027929a69ac67a30c8fabf4d39e7e27b851073f535d251c931ec9f8a6c154eb3759051d61a683a69297ecf4,
  0xaa3c342bf5b3b7073d053bd4ed3985a94ef53b5a7372522a7177ccc69a4b5374a50d23a86dac3d69a15dadba60aa759bac4a4f5434bba5820e3a94ba44fa1b4b,
  0x159905558f9404f51f224cb37ad365a4354940559a3c2c404a74f5265a9371325393f57e9685c14a4a5280d4c8e82969f4767a8cc5c9982a0285a4dd260d5320,
  0x8a841a95ea809f21d24750d8296a9f6182949d2648ea7ede246b2e93e50
           ]) (by decide +kernel))
           (br 157
            (chk 9 5 3 3 4 18 (p512 [
  0x327fcfceb74ad65216294c54bd46454e52fd3a6622f5593f62e4069a54c8ca0a85c3482a7a86a16b926239d465949f82bf441692988a5cc5494153a40d363b03,
  0x31abf491d27eae4abcdc8a98267d9e1a21ae777d742c8de828591bcf61df4b6346f10f8c97ecf20a7ea3361b283fe1a8aba4cf58dac9ba1642ca58c94721f932,
  0x53013e5a8aba60a76bacfd5190525ab1c2c80b4ca9a02ff10585bf577170a72d60a85a9227f0d3bc60a169ba2a9f8c14fd1516305bea7ae91615966e16cfd584,
  0x85c7c3a54a98a2a8088d1268b47c96bf4ab7f8671d235abd1523e8c8e98aa02d317257a2a69a4e16414b92a51523ad354cf5126632b634e5a908f598d35d6625,
  0xa34e422b6835aba439cd3868c11a6acd6d0533d69a7bf6530b1461ee964c5fe4161e22b0520a768b6ff2ed1da691574830abc6721477aec48696d32427ea96b3,
  0x51d2a6d2c5754b74bf45cc563a435195854d4065a54cb1a4cb31fe77882c35da454bba78a4aed6b4d29686a0269a32e99088ca1aef24cff23a829052af4f5762,
  0x27a8a915294de20315a6aae429fb0520ae716b1da69afc2d55d74a9b3d829eaeb10d948a59011fa632122b0f2169aff3bc748a6ba50
            ]) (by decide +kernel))
            (br 143
             (chk 8 3 2 2 4 15 (p512 [
  0x696290b4c528b11ad36af96c2c45c7b7fa1a5acd323b534644760a69c3531818576a74b436161fa7496b21287293638294962da70339c525573be9682c2e52bb,
  0xf6544fd5edf33132a27b4ba69fa2bb4b98c7537030ad20b294644d88ed356b3991d828a6c75630f2a6af14ae915d45e528c841d2d66d39b9054a537574a9172a,
  0xca566424b51fe7c97331418f94349f2534d3a67f4b3d8a5d34fd54d473e4abaf6a38a3c153a86aa62fd571f28ae2dff3d105b1947caa12425530dd95c5ca4aba,
  0x98a6e4cb074d3a42f884a3a8b8fb053e67e4fd868798357c87a7e41d3566474e930a9f9065cc32a7e839ec150f16aa3a6229cb9619a64c476434b923b3120a69,
  0x4a53154c84a1a7b0512f662ff45c
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 19 (p512 [
  0x36193d3f4bd28e4fcb97e8f516a69dcc74ae4239e88594645dfc8cd8475a9653563d18ec6288e6e3a47aa333d1593d616539473741ca4a683b3a5d65dcc60717,
  0x9aeb0a59d75334e6e8cc2c535d620aeb42c74d369620aeb9e886bae7f61969374245cebe90a5a87d366220aeb42d2d4c44b616fd5d93f11d3a66e3f65b0b56d5,
  0x537c858e0aeb584d33f6321519ba32879da5e9827cbacfd1d23f4e96995334c8aba47aa1afd55c2e520a694d5ec25d2eb42e4211daca52304a5d460a77835bd6,
  0xebfaaeff216b1c54f9608ff3e44cc2dfb290749eb29859fb190b99d70b58c85aa34b748aba530b29cfd57c85d1e32a6c166f030fd4fea6519a654cd3142eb849,
  0x9a4874a3b0533e32b517354e3a8aaaa8c90f4651d27cb99364651d27d4f4b345fa74cc67e8582cc792c6167c8a5d761e4c4ff5f875c2d5f5a90f1a687c2dd217,
  0xd21a43d4e4345950d2da9c99a58e7305654dbf443dfe5f99e17ed37a9df4d04c89b7f986acc345661a8ccf60ae91d2a6abe29d7fb38f53a4869eaa79e94d3d4e,
  0xa8a0a77a1a9921e7d3450959ca45990510f779eb2974c66164555b10e588a5749014661f0b54d87372ae11967b07290aba9aa7caaf36f5dcef988758fa439670,
  0x9d68aba5050834d8e969ac69222a75ba6121160eafd688cae9435671d1a634d531e50da590f34d62435fa3bceb608ef41455bf51574951304d3434749fa60d74,
  0xccf536ba1db3d3a6964a5533f75a170f1fa14d9fa428aca70624294ac6cf1da4a496a02f93b6a63e5674d166c1759de1a658a2af54050d1a654c69a2e1e1a660,
  0x1722deaba6a1b49405193f4574ed1db211ce8e9f33129a58
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 81
         (br 139
          (chk 9 4 2 2 4 18 (p512 [
  0xb4f5318e861cdd051424197e26e45b0c45afd1a4255ae927a14ae982a02509f69bbf44fccf29602e79a8f92d4fd3a43f59e74afc474bb679d29ac648cb9e5303,
  0xd4c134ce73fd624648ca6b1334cfb768fd2ac7e9d2ff3b48cb9c89be54aad1014c51a2965fb0d05748e71725dc7dfa20c7ecdd3b8c919284e75654d2327aa9b3,
  0x40572a5304cf18af912d46455b4d335cb9dfa2fd050e2809f28c91347cb9434ff99bf5773b2621d3133acaf679ce3bc67c4cd33ec60b9e523accf3f5137c889c,
  0x92d7c88d4b54a29632bb7e8c323a7c919948e74b66a29e7a17f2da6aec8b60ccc4b47f3fc9e9aa2a4644fe9642a2b050c12260b1305aa366aff749053b444cfb,
  0x79f34b2ee7e3ed0590d35d6c12965595d1429f9df2d0ff61ad519899a63b469cfd5b314e7061aacaf89b3c464ba4f83127c73c057257a944f626f91ce254a967,
  0x5cdd9efd0ff29c679864f27a9a94ebba59161fe618cf30c9e499174b74868a352d4c5213bcc513d94a3226486a329eca586fd7d89a8b196c14f520a7c9d254c6,
  0xfbfc44e6a8e8bf2e49abecd382935465da296968b99fbedce22431e6e94a6b4b18f3f1357dc044aa0291528a5a6f1f7c8bb083266969fcb51d09d828d196cd45,
  0x27a9ab4c8693582942cf0a5a133547d1d067d2e6a49cb60a4c521809531321aef242639752c34b9
          ]) (by decide +kernel))
          (br 143
           (chk 9 4 3 2 5 16 (p512 [
  0xa947f99eada7e3a54c96c7535768c17cccc82982748769a6a533c3fe0a94a3a67ba6263fdee4a4f93b5d73b07b2958627af917661c74475773b2033599966e7,
  0xa57e87fba467986fd948a4b0e6f4b0997e85b9ba7e0b0317650a5a698b5528a54551334d559a84f5ff094c44d59efd26a136b561962c123230ccf7e861ad4cf6,
  0xa17e82d58658d2dd255c67cfc4fdfa74cf4b7cd47f98251dfa3a5193f652177a9a7f6f2fe6abb0bb338fa5f83e94a2fc7d29487a9e2d869b0ff74a9a2ccc30fa,
  0xb0c829a6679da99172414d33dd863a48940532a57ec4c4a63a19f1d8c9354a57e7c8c327e6e137c98eab52869a30c51c816794b294f49f0137317fd2d8668afc,
  0x9daeb0f65882352f51618cf4dc688f798c742d4cf2ee0a5edff3519e9a94b33e423fdef29749054b4274c182a623b65a4de3b4b0f94f69652cd3d3a7e25dee86,
  0x52b064c90927e62ff0813051d86a2a80a6a7c
           ]) (by decide +kernel))
           (br 153
            (chk 8 3 2 2 5 16 (p512 [
  0xacbb2e5da465cea10bf39ccf314a7989a3377e894a1aa6c0cf74dc534f744d6a96b0c4da06899132ed7e3a542ff1ea7fac49ebe48ca6a90a6e7c9197eb9d831d,
  0x6c4b69ebb7fa3277855b0cff43626698698e996a973120439d7526ccf1874b8c9315fc0c4da5af709d67b445c926679fe4fc7fcc4815595b33d3f5fc4c989f22,
  0x46ca4b18aa32809193bcff4866a40dfae709ac552173846a7ca1a68c34ddfaf9136558559ce5ccc53f7da761773b19e5296d3de634719f3589bb42e42a4d6ab2,
  0x8690e4569a176592fdfb033a47bc4c9f9774fdfa588c116a305864f95699294b190867c4c5fc3426cc5869035f9f6c10755fa6e69bf509948792fd572862aff0,
  0x26c
            ]) (by decide +kernel))
            (chk 9 5 2 2 6 19 (p512 [
  0xb7b87fc54fd3e50d15fb0ace8aaaa4da629a98a09b4d60a8aac5d23edfb2914760853cd494bf5ce74c644a5ce7c99e43505a686898a9d2d72914eb97ec76073b,
  0x5224e3ae908d34c595762ce7f2d768b594a76cb60a29ced7c8cf2ac5599f4719f378ebf62614b21076cfd3789bf5f6759211d2678ed3a4cf9696a5f9827dc4ce,
  0x7e22aff3e48a9133ad05436ae20ac3749fb291d23ac9b73c666f031053e5151fe44a1a5d92d474bb46d44c52031909fcd493968c133d3115b217f8ff4552133e,
  0x513466963e54e689f6fd3a439cb0972c38c8b98a91d7f8ff74a9a1ce899f7317ecd486a2ab5a3230d362fe9a7d81997e8cb9ccf3e5052cb1d7e830e0aff74ca6,
  0x925a993450911ecf5594b23a9952bf6261f230e5282c54fd44d217dcdc3fcc39887fcc5fa415d216a86d2c7fa3ab5cc4bb3ac2c60ae90fb98bf68e1cf1d0bf5d,
  0x44c63a30c319fe61a2ceb08b6184687fb58cfbfcd51d14a33e6a61a3b19828c332296aa29ac165255cf74fc5b5fc22d4b969053ed8490ab5fee92a616d665f8f,
  0xd434c236c3357495925cc3d24fb7ec142be54b0dfaab8e9828abdcdff1d05c9fe89a591d989528cbb67f2d18a739de5ad0d2d68e7b833e5aff20a7fd1cf774ca,
  0x2fecf332c38c87c9165d69c75fa29cc331cd33fdd33127a7f8c58e91d74c84414a89515963a4745c995da4748ed4532fd2b460a3a80acae94d5fe3bdce2427ec,
  0x7f869a967dcd49fabf470f2509560a17691689aa93f51da6f914e619490f79a845d2dfebf2edda1424ebb50934df28d1fea39da7da32a53222accf4485d972ab,
  0xb551c149a5a7ed37e9ef1d0e7
            ]) (by decide +kernel))
           )
          )
         )
         (br 61
          (br 157
           (chk 9 4 2 1 5 19 (p512 [
  0x3ad14c52d5992d5cc4cf78e8b34c4194de2b97440a249fa4e416562ecea9323ee72d6cf08d89a3e878c859626b93ecd325a98aec448b92ed5649c6459b3e7aed,
  0xa4f92b73889b14e93d5322f44161eab27ce73bd176b10f4b44eb3d5698b463afd10fa494993ac224f498f961948a8cacc2ac3139688d3372d3ecb9988b925a1,
  0x291f72d0f969e3e87860c4ed67dcf487a56d18289e9ce82c0d1308713f81b9c9f2d2ab82becd18c881c150f44c5c5d239d8a7aa647390f39d12b99ea8b151306,
  0x345a61fe949f299968873dd137d886a5a9929cfb25a0f29691b0d9491f7ca544350b216fb94a3e871728fa1a7dcf5ce2af5523e3e6276b226fb292858f78f9f7,
  0x911a52aad198290f77b4449b4e89a9c87a2643d576b8eba43fe26958f94a53d434ff4c8ff42c5cd5ccf458f91fe67c0ed62570b6887fa527c894c3d0d42d175d,
  0xd2969b7f895977054c46990523449cacff4c5a224f05539052fe95a6a98a6c7fa9d6ab1087cad3d4653f82a02bd232859de7fa7e065c4c1133494c45357f6794,
  0x328f93ebd0bb2be7e086d34ae1e75aae0a2570f2528cb3cb5069ad64e879298aac49489ac15015aa32bd85913484bf21e4fd0f3de26ab176931722bb353bd772,
  0xf72cd8e2d40e28ca9e0689a05ce27cbb44cb35c90d10d94a6a7a9df031625fc4dff5709343d2b44e1a43d137b853c3ceb27e87a1d1f27c3ad1387875c3d4743a,
  0x2cd8e42e5b1d0ad49ae4829ea81a16778bd8c8938988cc744b60a858b590a62b1868bd3e45a88cc0cbb38a42b1b3c81a267ca1cb0a0ac3a330b0ad81ac6d1948,
  0x90be50b47c908fb416169899f0d10d858c69590b59b1c3ec43e165da4d4a6790d4c606ff17a7c90533e1a
           ]) (by decide +kernel))
           (br 133
            (chk 9 4 3 2 4 14 (p512 [
  0x2af4bb1724aaac1f52da4d8c94a5a4b9f62930f51e0a932c2b3c0c96894c3e0a42455bde6ab310557c4dfa15e67c9c4dc0c3be8f1916394a4254e4e8fc3dd32b,
  0x5a7a881aceaeb560869a3e5a8ca97284c154d5e99f3574c9c3989393a3e43d059aa8e4a505818bd598c53d5294345999ed125a948c7586935d15981a26b5ab88,
  0x7ecd6531f16352df6768559f7133d4b92c3059a9013e47ca032da393525a80a12b93154243c8fa272d4752928f0d29a94a6a4a4fd329eb5d0834f98ea3bec5e9,
  0x2cd6a688ff2d4b93469a25d0544cd10953fcb9a4bb5fa274ff39cb1166409fe284d13d5fa569d2991727f92174ad489bb66a434b53fca5d34fd0e6a4a32465d2,
  0xbdcff3f4172af739fe2d6ff23dfb2d1492e6d6809297eaaaa6c3c21cf78c91990a9a2ef1934c5ec15d244dfa464f53bd5b23a90ab74d434fd96d1c529fea389b,
  0x5a
            ]) (by decide +kernel))
            (br 149
             (chk 9 4 2 2 5 18 (p512 [
  0xb14a8eca4609699aa7e9e89b86ba44fe934d424a5a0a09594a6aa71264d54e4da95fa589d30f09b4d5d256ad45258298aa22749aa9c9b8789d2b4b986b9e06ff,
  0x14bf29b0d43c4590f4fd726290f5f8512fd77130952fd86731fa4d9722c5058ea424b52113a5dcfcf78997e11a9ab0ce64161ee95590d484a53e5057d84bb0cb,
  0xbf4e90a529dfa62a5f4f4b23a1a274d253582b1c7ead6a89f273cfc4ba960bab2a94992fc82a6a41652a77ec3d8623cb5cfc29694ad6a77ec3c7e9d2b5b1d364,
  0x22645bdc7bbbdd2ab0a57ea4211c3764c8f49858d4ce61fb3d14a2c4e71f1d321b18b11d29363877ba56b9f89a9fb0521ae712d25aa4c750d2be86c252e11a53,
  0x89ac4ca3c251915b87a325357f53828a72624fdce82becbb948c59de9fc4cf78e843cbfa9987132edf22ae53c3c18e338fc5776932f759905059cfd3543e0b13,
  0xa932cf16b90a79889b29ca5c74e6b28c32cc5fc651fb1ca4b591d24f1f43d867d9510b64a8f291285669d11aa393240c35fae709fa63190a30917e84a1f3576,
  0x8727464898f744ea71d22675a32235197b9eb2925a94bbc54e26949ee8ecd5d2cf10520a7ca3ec22b4d39865a93d829de7ce1d5d948525478ca5a76a6a4151d2,
  0xc17c8949eaf9119938952fd3f76bf5f6c31f25d8f947a3a2b4b1dac82a3b5d949472065dab7292bb1d8696122ad11c4893d477a3aa9a3caaa0b0da6875d85531,
  0x7497e9684d5a260bf4174a5478fd8797e44ce940eef3f05652ee940cea3f61f272129490f2953581c7e0a2fc4d5a2a8a530f7684153a95314566be87a92969ea,
  0xfd1fcbf1d681e4d670819d75f2fdd2abac44a51347aa64091340dfaf929a27f1347e32
             ]) (by decide +kernel))
             (br 129
              (chk 9 4 2 1 4 17 (p512 [
  0x6a6b0527a87c769a2e4a6acc934f480a5287a649f12620aa561bec5291a4b972aa95a50a32bb11d067055cca15550fb59477da9dfa5553d27e9eb0c8ca7dd327,
  0xc4da7c7f9862edd2d3252828b09430574ad45393fa587ecd53d679d30f4c8f93fc399fe7cbf4e956c7cb99662c70539cf9167299e8e7988b14166a5acfb0cf8,
  0x294f46196a8aa526085a986bb9ac145d94ad37f90114b4bd5c94bacbb2841da968084fe0b6b59976fd6784dc14829feb51367fba41f60afd4f89eaecb114a9ab,
  0xbb79e6631d7e9294f5d2344619276b26caf9f677a6b4d14e1a773b59367dbf4e99fc3c5ae1e828b91731d3e6ae4c49e977a71732ced673435fa0bf3d4d5d2475,
  0xe296e733e1a829658eca48ecd5fa27ae71f74d3e42661a9aa32fd3a55b3f1de12653dae629eaf24d49adacef5e4fba68ff16f29c67adf67989de7dca51916f16,
  0xca4e0ae9044c74f93ee62fd14e779fe1f27fcc5fa0ffa3c15d34b23a1d65db3cc38c898bfceb738fb4769a046937053bdfe8aa332927d31749192336b344fb1c,
  0x3bcff3ac26a8
              ]) (by decide +kernel))
              (br 125
               (chk 6 3 1 1 3 10 (p512 [
  0xeff1f2484f951d872708ca92c3948ab14ea39573589828f31b5c653543e4e4b42947561839d1d572782882d1d55524b5cf49e93d94c249892f0d2b698cd5cefd,
  0x52c235514b67
               ]) (by decide +kernel))
               (chk 9 4 2 2 4 18 (p512 [
  0x4d3f0505995b4566a2ce7f0589b0dd24650f08f829f240a94218b927a744c8776199ebb0b982acc25e965d94b7ca0a3b54727f052d8bd3153a19cf759aadfb27,
  0x9c7f8b3112226963fe1f317e9cef956c4c94a8e7390513e933e6a610543d9f53a684a566e729c389f294b0e263d5133dca9c742f626076eb424bb679a651ca6d,
  0xdad0504b3fe0a8ecfc4a59e7fc7dd2294416f259aac8f0aba4a033f1771f435fb2d4c8a5bdc5f96a52d0d51c68bf556275a6ff2f49a9474d69234e3e87a32ed3,
  0x64bcfc8b9689d14eff33c9fd84699495fc74529db2d9abf51e27ae73dd0f4fc469ff1f1358ea0a3fcf743e52e919e7f8ff5ae6a868e98ebf452d3f7f9ce3fc7f,
  0xf357e90f4fc8718658aeceb1ee16a2d68f354a50f8290522cc38e8c33bd3551c9a887b0cfdfee90c318653bfd538e8bb284a77c8a123519529512aa8ccfdda29,
  0x8e9d13f55d4df3311422947f966c32f4cf06259a7eab8e8a8966c333c2ce7eab82cb4475a68797b2df1d5f69652e5a474769fe3b56b8ed2c67c7ca59a32dd3a7,
  0xda82d2cbb166b5976cf1fea50896894e2144ea358652d9e29c2ed56a11a659a74464ba44ae5da22444c757a142184a11ac7469d1d4a14a508bfa3bfc284898ea,
  0x96aecbf7f8a3aad1f2e427eb12cd864d50f55cb45589faaccf7b9de86c74a9991a39d68791911da5b3dee435df291764b4ef4d696584bb82a1e5752d9fbfdd21,
  0x2cf4ee71a239cff98a7e3b5059ea7ce91314a505126c1679ce1d25fd7341926cf39e7e074ca6968334ce78fbac5a9ee415723dd3d18a7bc8502868389628d08b,
  0xb96190552bfc96a62
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
          (br 76
           (br 96
            (chk 9 4 2 2 4 17 (p512 [
  0xbb143de92a8a0aa13d63e414c51ce7f8a540da262d243fca1a498afd89847c3d0521f3718b2926e39da21eb0343d1347d5e7a103abc3c4b91a5a9eac32c61b1d,
  0xac80a7a968f9599763fcef5650d85c4eaf2116243cb51865abdc479feb1a48ff909213dc909215a8ff4bbd4829ea41503ab9fad1059cdd4282a9c90b16564147,
  0xfe3ac7cbed2d1f643e16ff1630501d3150d858f92c4bd7d90f5990d205d653bf8e730c6394d4b4a4b1e0220463b0c63ace3e2c61b0b26e4150b40905638f586c,
  0x4b43c91afd1863f4c3879fe7dc34d13e88fa2686c14f93024b692fd19e869f268d367a1497e9a2b0a9d8b2911242d0f94a5a82887a0a852f58e1873f12e62ced,
  0x91743cb104d9cd57858f98ba5686d2c8fa1b057f8ff15f42d3bb093d4dd2759ea30543445e6a7f97a82bf6272d14a1e581565fa2352d688b3104469a2912561a,
  0xe166975bc67bf461ade30e4e12a43a946f9ba3c829624147ca0b4d93b1e1e4161a14db590182c2d331de4060ac74f50d8f86897662bf45d9377a98ef9435618b,
  0x16564dcfd16182cae262844f89b4ee6f0539e3e3e45866b0123e958fb9ba6afd8bcf4809fa5899e24d1f3fe930d26a589591f51a629fa2cceb30e6e24d2b2cd8,
  0x142932ccb14140cb01829ea4061e58c9c5096a42c61c04f91017ca860a58c7c809431320a294a12d51341603170a14
            ]) (by decide +kernel))
            (br 126
             (chk 9 3 1 1 4 16 (p512 [
  0x350c748f88bc3cfb9ec34274c53ea3a216438f2bd0f2c541522256bd1869118469922817490b4ed6933cb312a4890262d461a26b7d18a917a84358662a467b29,
  0x8855d125fd9e1c67e14b36aac9d59c4c0c49dc3d2d89b16a21ce53957494248598af73a4bb10b09231e3ebba490b68c143b566166ab3b4769f6922edf242d8b1,
  0xa8a84328891957b0189cb45ea120fe67a1e85a0b1319e63cdc43e169d85994e7923455cb6261fe972cc9aa770f18e62cdc2ae272da58b329c9f8eac2aae0b496,
  0x951828f954616ff14282949958619670b4aeaebfb1e3e1a4c33b4328c715e9fa96ab828a92b66ad118445ea27498a68859b44ad55a443b6a69a88b11259aec97,
  0x8c326aa699e52d4461be62e45c679014a9ee7ac2c85cac31e168b9d295b0e4e2552b3d44f676958ed3e66e42d8f0f59868cac3eea27cc5d2782880aa30b4cc69,
  0x955480b9c68c1480aaa82a7433d673793876b44848f92053655e56c3186c50e782a12142a533ce73e5febb8fcf4809d26298e4ec6290f0b4b880ccd2b1f33d61,
  0x1a2614da67486194355828bd2aa5694a7bacc7ba6e6f1f212345059a8c3143335d98a9b868aa2c3314629357fa122b6d1314bba9c4c50891619a262c5e56284f,
  0x53489bb4c333d0f2130520b3f3e4688689eb0f7b9d234449a1674ab5552aa3e55ba8a3e272b2f28090f67ad218e8d30e7e3ecbb7a8bd344f556c5c6
             ]) (by decide +kernel))
             (chk 9 4 3 2 5 19 (p512 [
  0xaab1deb39bb3c6391a55c148798e5dbfd422f51342cab9fe5e9873734e42055b4e27051fe1a8a12c4f53dcffb591334d332c527bfe442cd9e6890f5ec865b1d,
  0x1299b0cc7216d3083678834ee16998ff8991e639a70f27a4f53b4ac7fcfc95bae9231cb31ff3f9494d4f64f05588c721663c3cd31861d6ab29652d1408bb2761,
  0x5365687cfc678cf21ab148576a6cedfe33cbd27e52d2b7fb0c829869588d2a4ef89aac8998ed38bcb47a9de2ce1e698b30c3698ff4dcfd27828be8becf25685a,
  0x9a6678bc8444c89aacef868b34861e21c5b4d248ac54727c4d91a54cb34de26a3aad1f112559599fad259b0e0a33d0f099aad5352d6b67c4c5360a9acac4d626,
  0xc216ca9a4915893f61acc2feb32d61eab061cf5a24096aa5828af4fc85a1ab534d0f8bca48793b44c9713561cdd7f43dfe3fcc329a53e770f5fcd385875a1661,
  0xd4d45ad1719c2d47e4e94a33d360687c163f3d19e779fe2ae59b3e1e187595a8a5c2c25cff58ad4d37a90b43ca889b4ac5524562eb1628f8bd8788fb0d2e75cf,
  0x6d328b556a3e2e0cb3706d4886ab6c163e142b17acd411f4b81a7626ec334e6645d051357fa0b371ff4922eef958c318695a768b93e87c14cf9389b92b8ba774,
  0x1054dc61c9ccf4ccff103828619d70111a14b0b4253f5e89fd7d4d42c81a7d870533e4e7f86d2f49fa676d2b4829a65598f6b2124cca7c240a30cab33ceb17a
             ]) (by decide +kernel))
            )
           )
           (br 86
            (br 124
             (chk 8 4 3 2 3 16 (p512 [
  0x226e5f9eed38a62acbb47889b5831176ed21ea793c4c8594e5dc7c8f9cf33047aad7e235824ecbb52cae6a47c7396959a072b2625dccc959570b9490b45e5afd,
  0x59032cc9329c42d2675a3cfa44c8988f968ca63a6ea199d5c50845ade639673b13fa9a8ebf15954caebdd564ed67372764d8bf5dc7c84a7a81c9ca39ce87cae6,
  0x3c008d2a5a7a8f88b9bccc7d88f9bcac53917350d2acc841c551488a7587032913e27d557d8fb4a52147d0f9985d926b127e2f2d12627d2111e859272b2bb134,
  0x16b31cff2
             ]) (by decide +kernel))
             (br 148
              (chk 9 3 2 1 3 15 (p512 [
  0x51231934c24e1e2351324e324cdf6c10933ed823dcc133cb348bf6162cc6790e87d3dda1e51510f559a6e911a245a6fd8b8b93fc2e8bd8c9f6c110b7fbf606a5,
  0xbc4bc2ccf1ff311362ec9b378bb8b94e42df7152932160ac4958bd4b99e33e6a9e9334ad31256b3399ee15f197dbb4599ea7e88abed1321ee93f5fe24259c3cf,
  0x12ebd458953ec975d9a61d2bd49c2dfa42cbd33c7d8bf21d2230867a453112eff39bf51555a34599de7a8819df0d7f97a11b0f25cd385887aacbf4b4d38b89b3,
  0x39e16267651df4f8a8bb42e1a206ef17685c34fba685ea6d0334dd217653c0c5d99e2fccf86b9c5d9ce8190367c5c5e89739da667873c34735dbfc424fb5e9ce,
  0x53cf71fe90d3459976595fe2ecd32cdcefd0bb999163fcfae91228c8fdae860bf5f6574e93e83cb04b999a130b2422fcd317e609cdfa1567974c5c479ee2f493,
  0x59473bfd0f
              ]) (by decide +kernel))
              (chk 9 4 2 2 4 18 (p512 [
  0x42a4aad473fea61ee2ad12bf46c4cb7a262267bccf2a9ec666243d7f545171665d95352e7e286d3192262254f4acf747cffa99cf319d91f2b25091a44d6e16ed,
  0xf1fe85ba4cf218ba94a89422fd130b954ee33d2245d912528a5a88a193a3e34e6f478c9094fc89c7d175466a22644cd4a509d55cfc899ceb39584dbfc9aa8e3,
  0x29b6d34535ab89991ecf2e5d3151ee8998e5c88f2f5d319232779727f89b1f687bfcb960c86162acd30cf85c541ce4fb04a17ed447f9d28acc45ec64879f64b5,
  0x7ea2a26afd1fb2d3a49688b4ce6b131a626ae989c8496a424cce955e6aa6c7c4d499d260690921a6a27157f93326667ab67d8a8977133ee5afd1625b51668959,
  0xa8f9ea8691599cdcacc3e1610e3998eab17a858cf42e9b0f2fcd38b83f9fef53de5a4d4e943c74c2c5da1f1722ea721690a62fb608bb29dceb111e4c53547d19,
  0xfbf44d583190cf182fb7ecb54d29289c5449a3225d827dc86161753a6a284bf5154645b4e9425fa8ad648ca9b31053a1667a6c862ebd1365da264cd0324e49e2,
  0xd3310694ae6233e13757ea9a40d0b425d2ff11e4d51f465fa8aa1247c8988fcc54943c89cad099a8a4a631396bf46995789a13212067da27157f8ada4e849d28,
  0x89a66c12d48c8fd558ab9bc5c4791747c8ba3e877ea26e72660
              ]) (by decide +kernel))
             )
            )
            (br 71
             (br 137
              (br 73
               (chk 8 4 3 2 4 16 (p512 [
  0xa4d50f16282cb4a4c7542e92528289fbb46797a409871d3041a4b643a949f94995a3b057e89aa531728e7bc744768f05748769b4a533ce93ad3a17a61ba61719,
  0xe495828871565dbb46390ea550955202653fd2b2e2ac8bba8a032d4361615ebf2a240aad0525a5f8f240a863afd14e1868bcad350a59aa260a2bc67a2eab43e5,
  0x29c5794e8921cf71870b14f0d05cbfd53558796187697a7caac76abd7e225f64f42e66afb4362e15255bfc528e31796884a
               ]) (by decide +kernel))
               (chk 9 5 3 2 4 17 (p512 [
  0xea8445d2b9a8b1416525f512b5748e92d4af284c51f6869ee2f4b13a4a132d8433d7661a243fd872b608e730c5a9823057a304bd5285eaae8e4dd86e93b6330b,
  0xacb79ff5b4b8acd25011731d20335529277c896c059e8682260a55a6617a895ee2f35162a4c742e4b1829df1508b16199a2eab9b9a72911a2946d2366a4cd498,
  0xa70af31512ab17655b3c275865c912a59e8bd4742accf295135196a1a2c4af083a5b0d2b172404b957aac2e4c3559d630e068b74c5c4588490a69ae4c555880a,
  0xa948e8f2810bb9994e6188e8d25bc49312eaac54882a95862ed4e3f49a9de6926250c7556e90feab9de7ea1ac145bfc546da186234c35fc066a20a45a263210e,
  0xa30d832d1fa748e92c5533065a875d8ab2ec5a901416c2650a7285764d4672ed56fd418891873513a2acee5f93350c745d8bb4bcb5a67d844cc4c31d41758653,
  0x641b9c1ac2d60699ba656a58f70a75e9868d2928792ea93bc16e3a469374b53513f8ea570f9998616d4efd559573b458ad4a4a3a94c149f85bb0afe2a2ab285f,
  0x76295571d7eb3c1947717655c644dd872d828fb2ed371ee7d9773126267987350a52865b051535599ea3976f97e8bb1f29ab0d828714a12cb125645cdc87619d,
  0x51e6e2528ed65012dc15d2ab27e2c337a8a2aa4861a266a4de5a2ff053de3a24e75976a3c14f7948ab0a9558bb7ca6f474b44f52d93a6f051a782a6e969db351,
  0x8c9059e9054066a0752ecc63a86a74a98bb469864c53f26e8d30e8e2ecc326f537c93708d2da6f4730e0a4c4696faa396cc0a62a9a8e82903378e8a3887986a7,
  0x204f90bb22c8c976a70de8aa7eb182ba45e91a204bd414e2fd1fa7c9da3a68e0c422d2b82ba4fb9ba94a388297431
               ]) (by decide +kernel))
              )
              (br 139
               (chk 9 3 2 1 4 16 (p512 [
  0x4a5a5a7f294f50509f60a7e29cbf61ba6323acfb4044f9d6e939e621624f86660c2c749865bcc120a5f8ae9a3a420d93b7a7e168b0e74a5fa61bec74bae6f03,
  0x9e20b3d4c53eb10b94161659d2d2a59eab74bac1fab9584a6a96f52eca6bee6a40553080cd6965dbf44d45eaa69675a4ee91277ebec295f66094b74ca67a2f43,
  0x4e2fd055084f3ec949829525a60a1c76cf47dc6426b517d99e85c1462be5fabb20a9493d4352b12b2958a6219e737c8f53ecf94c53e20aa742c4993d53a161cd,
  0x33c99ab6959870f20aaf2025899e5791533d0661ba5560ca94d3d0d4ac57a1e61a32e93e4465d2959f2579ce3d4e9589014657ac149c2c12637becef588bd415,
  0xf49b042bd22328b9538ab448a7608c3224c140480a4d7b3f061ca52a31d0e82a95fafb13e27d06174828fb7e96a74a7c5ca743f61e74a663a56a3f4e946a9586,
  0x92361e39d052349d2ac5591aa57e8ab74cac5884a8f25ab0cbd3e64e27ca515e93a4c68a0d1a22dde2f473a0b5117a80d3461861d460a4157a17a539cc671fca,
  0xe62ac7327cf5434529dd16fd156e907
               ]) (by decide +kernel))
               (br 142
                (chk 9 4 2 2 4 17 (p512 [
  0x8ab27cdb4a721b0511626c8b7fa170fa68f507d22dce61cacbb27e2e4a134657055ed0b0bd2054e4d8a7cc53e50899a7d2b2a45eae5195f8509a32b82d2dfb03,
  0x1633e1a9f2327cb9dd6c11d657d293ae5629c692c6625d8c33fcbb7a8a8ccd4749d292532b8583ca16829c4c54590510a46ac61a464a7dfc2c51a52a17494d8a,
  0x53a482a950f16a9708350aec5e9053a49f6193799a6c9b93ef71ee74a0a86929416329321e5a951a690f7484dad61ab18593326e29cf7829372ee16cf3e4466,
  0x576578bb5c9a62c4b949c2c2e61669a7c4d972559a657a954215b4ae664b9332565cb0e5a9bbfcf743e62e90fd1cd2e1054bb0e7e39c5faecb19988b87a4e7b9,
  0xb224974fe9696bfc54a0b275d9a627eb11a25dccd8610661ac4b92f452b4c58868b0ceb9b95986c142f66f0f1865ec66160e699bfc455055f49367bacd326646,
  0xbf34c43d2d989a23d53769854c5db3c8998ccc24d764bcad7e2860aff3bcf71ee67986424d1546570b20a95a6620a7bb3c9f5f95e12
                ]) (by decide +kernel))
                (br 140
                 (chk 8 4 2 1 3 13 (p512 [
  0x995881a6ce709f42c9b81a2c57e06c30afc0d862fdd630d56e91cefd9bc144fe561ee959ce93bec9eb0e8e2632728e5f9a661ccc4b94abacae524a5693bd76ed,
  0x355c57b4785ba460a7a4b898a7e5dc0cf767bf453986949614a5d27e89e9472ae7efb55c61ba474bae4e3a4ab85955186a72e430d267395651d29818ab7bbf4e,
  0x11a5ec0c5a9ee869cf2925210228cd5294385ea6c937bc2c4e9ee26abb4ad37052a049ab066622e6ebd2664d45ac0e6ec31552c3
                 ]) (by decide +kernel))
                 (br 133
                  (chk 8 4 2 2 5 14 (p512 [
  0xed624cd15174fd5c8975a97aab74981186f50c32c50f34caf2f66ee920a254d17db04748ba7abbc415865c97a1f461245fa5a5053ed832b1056897260ad54b29,
  0xe8c32f51a9b92b30d562ecf5678c57c895a1a9520a58a1a7c97aaf2e433cb186ad582344ac9eab54dc4693626c975ab0c3060a5a8fabd34c9393acf11a25cc32,
  0xee1eaf75655220cc34ba0a5347698697294cf12b013e64e8688a9fb590e64f99ef91e4bd0b0c064e8aa5686c143be2a86a1c1345aa67577aa1ab160cb45c8815,
  0x58630d56cf93cd449ab22f61e508fb2f5f224c93c3ca126e7abe6ae2c52b435270cf30e6e699055250f4de5624c9f20acf30e4f4d12b3293726cd5d3150a54a9,
  0x60cdced0f94ddfa344c182962224f71fa34e6e7a8c334eb6e93e47b8ca629ea5db04469d2eb1d2415767e90127d2b2d
                  ]) (by decide +kernel))
                  (chk 9 4 2 1 3 15 (p512 [
  0x5b0e1e4dd0f136498bf5d987337f84a9ea4b4bd2349314282c0e8e2359ef9101584bf99bfc46a4e869de958ef6785fbfd5981ca69a04d9632b81c14ef43dd315,
  0xf9619d72b20c416568b1027c87c93d94cac9ea56ab4a90143894b04a18289326c972624cca724e562ae4ec3a5bf5cf0f0e72fb3528499d1c94c16061364a5379,
  0x3044592ea52c449a6e530314afb7f89abb44a9f6a726cb293329e5625e5a0074d93aac7f9f2a50a768927051294aaae9696209ab121c957c87e9f32b82b05860,
  0xe49ca45dbfd632b6089d29c988c32fcb956e569bb9cc1206cf1374091a34c977399eab7e9db0d262829da5948d7d85ab4d3752dd226a5c96a4c53d5e9622bafd,
  0xd29e4eeb1eeab9482d4bf94a5a972242c49b619d655c149b92a4e952759eecf958fb3ad471f72d14e26c98bacbb589f620a9bc0cfb61ca4136e914ecf3165219,
  0x5e956186972250573bec95ba4f91d69683fd873f19f3334c4cc9
                  ]) (by decide +kernel))
                 )
                )
               )
              )
             )
             (br 66
              (br 126
               (chk 9 4 2 2 4 18 (p512 [
  0x5071ae913aa8891cc2ea9cf2c51135594e14f1363976a10349e4a1a6a56622747d1421e48fd3662c513a27491679a6b31427388bbfccf55a0a254c540aee7af9,
  0xd53b232209eb51284748d6465ee4f9513fdeaa507a9045d53936508e928450ae67e30d4a6d40c74a48959765293f49509022acbb9a8f70ab6397a79157898cf5,
  0x225ea1a8b253c792357a0f2bd6281aa94bd1957261989132ec5d9fe739d406cf75c976769cea50e73b4ea52a7c27ebfc8a34112a52349f4ee92a89cf055087ac,
  0x2064ccedb5852bfd133a5a64ec459a64dbfe1e1dad39b89f16da9b0e329d07234ae4314f2329521e4d28c862c4cd30f2ed07944cbb4198a2daa8c4d133328aac,
  0xe959121872ba4aa257d499b94b2acd33ee7b3f1a3698cc143a8a726d7a6789dc8a0a2e2ff4dc61a069f2cc144f239cc7449d2a513e4b912c521e959ce46a6ea9,
  0x8a24a55c8509a35716b618972cc893b6131305cd5c5327586102a52759e5ddcf1f2eeb59ce34cc38f96b95c5c43d86739d327109aba7e7a5ac81a3e95a9453e4,
  0x1c4ee32508f33d565ce2ec63c64bd534b49424693d3d4a62e4cf2f6d7358b8f71377491f43bd616a52c2a894a294a491a74afc46aed426884097489a568facc6,
  0xe9328f5524d10b238b3d3a3443b94e91548e950889aaf350bb50bb48f8ed50b9e628686539d178ca34343192ce623e9424dcb8c4d0f4ac9b93d89a57357f8ed2,
  0xdb54d98844cc66a23214c672b8fb4fafcbb5082ce32a92124f9a25da867aed22e55d0b39c559ce5db3c74972508e92e4a13fe7e679b66a2850946450a5dda810,
  0x19181c7d132fe89cd48f9fe47c879ab9d19151404359ac5c146267b8ba74c2ca8ad25a56d9da2e4ec899694651fa39199d
               ]) (by decide +kernel))
               (br 116
                (chk 9 3 2 2 5 14 (p512 [
  0xb9d71947426d6b19c7faee071f0588fea727dd651da661c9c75aca8e93e43d031a6b0c5cd15890f559ff3b1a6172932acc3ab9613fed62ac68cd49ba4cae7b05,
  0xaeb58ff31ebe2fcc7554651cd0653d1f23e819ff575ac2aed673b6a345a6ae75881b5971546120c3ad9d757212bf99e4e45d014651f44e7ebd9a9035dd7f14b9,
  0x377fc7493867a8459986c19b92b5fe8e23f0b22a2c63b3b18646859986b16747d8e97b2ba493ba892b30cab0c12769bd1d7a4994a4fd5751476322069f92b47e,
  0x5e829c9f4cdd6f5156f72f45da2ea4c2c67a6a858cf2f485c3cd377c256234d1919e4f898c4d0b8c97ef74258657d6b4d444c3d2b42c9988d26b0b4ac95c4d57,
  0xf464d329dae6b1721a09b42e43552433d23e22685d564284dc57a3dcbf2168fd5e6aff2265f9822664ad6660d5e6e43c87bdd09a588988d85a32f717f909df09,
  0x2ac9b936608db3508d84a1a142aecd66e87ac41c4ab0e2818c81458240c666ebd081a025ecc43ae1e5f956699873dac861cdcc71eaab2328599e3acb
                ]) (by decide +kernel))
                (chk 8 4 2 1 3 15 (p512 [
  0xd8a714d861957b1940890a04498a699ac61a16220315475ce3f8d182aec9f1723e8bb33d4218ca64fa2c3ea1e828955890b4fa4c207051030f528c34fa6dff57,
  0x1482a76254ba3bceb9a8c35cb9c898e75c93675c744658645a6616250cd4ca295730b9b86d1ea6284fb14a6f91ce82a268597b212a2b698a7c8717ac744f94a5,
  0xc77c885b3c85a7e03051366190542cf507985a268eaf6325f8a712642d1947576a523227b0542d4a20a7ba94758eb0d722c4b3284c706f2c54e509136393d5cc,
  0xbac8aa3a7cace1e294cf50cdc339016157a26d4b242bd7f861c84b592ab12f616284b1186677cbec9d9274ec8bbee7a9a92b4ec4da1693a6a33a3f7f90881284,
  0xff554458c356d1f85a5611a67c761a30c7c92e81a9ca5409722fd6b13333a56c314c909ea80c2dff0f1fe23e26d275466695b0c529630310353
                ]) (by decide +kernel))
               )
              )
              (br 116
               (br 133
                (chk 9 3 2 2 5 21 (p512 [
  0xecb18accd562cc2cdee81b05211354158290af426dd64b97612e6f4d58626cbb25d35438d352ac46092eb5a1e25e6eff296344b14661e2966643cf790aad6b29,
  0x9dc0d068291a4d52ebd8c85d923571670f1ff210bb2f45997aa797253ab90512abb2f4ce8b176699ee53d2b33b0c43eff172965d94b2eeee19dd643cc32ed9e2,
  0x6629f7f55ca795758c1481b4e7625c5e9a2b31a30314a166cf458d1a7c14d31622cd2a5290347da6c39b84685d9375d4754ac12cc9d02ba3acf47d4ac316645c,
  0x8bd8caccd320a424d38e8b541692203273dc80b4e6a3de32c3b5cdc2c4bd4696317a9d29eb98296b55eaa49c8f9ccd122cb291355d62d39a83bed63ccac58b4e,
  0xda4a2a16661b44652b2898489f30caf2f64e474ff999498f8bd8c8fd4650347d4d17327207159ad5efe1333bcbd1fabc7322c6897a19e4f92e532d64e33cbd95,
  0x1d5d1a6d119f559a915476ca1ee829a71d44eb20cf358cb0eae09d49d665aac4ff0b35590e8caf4599fe8b10ed30b51fd52559fec30b367986588af2ccaea9ef,
  0x99b3cb9414c1ac822c8359b3cc12e6931d29aa4c5452c6459859b456222ab1558ab5a8b15ccd484916ff0a5a48b32ac8b9a9358c91999af4156bec54ffa68b36,
  0x6a5fc6721ab516abd166cf9dc9c558ce58841af46197aab43467a7632434339debd0cec329eff5a8b92a3194248cc761f3306096ab12f4c33fe9a8c8f5075966,
  0xa1e2ccb5589475e99f579d8ab2c422d865e94f559094ec150fa4cac8aa32a584bc64d39a8a79a74d476572114d828acc3e92344d309f47d065792b475a6b92d6,
  0x45c5ea3a2f51d5cdac2ae33570fd5ca331f1568b8bfd263a2337f8fcec5ea9aa894d2f4ab2331f3beae2a2b92aa2addeadd5cff9a88ad6ca7
                ]) (by decide +kernel))
                (br 142
                 (chk 8 3 2 1 4 15 (p512 [
  0xe52d4e25aa3d5d2655d17187374593f5d459d47bd97e9baa6899ef6b95845aa41d562bb274226a93f66e639760a624d764dcc52196aac4b57684a849fc3e66ff,
  0x5c1430481436321197ba3e2ae7e47d3fa99653de8f5728e0fef7416be25e3f6b2670d1262a66755ad645dfe26c31056397620c2ae6e1de5a9715690a25862262,
  0x7f89a9644e5629cbd2c4d38ba7645d0f44c388e663ae2bd12745dd689ac5262f48993a9333d4a4f9494643f61f290a134e272d089ac5a68c9d68bcec9f99f2b5,
  0x4866eeb142959294ec5324ebf9273de1e26f0f45e124f52714ce7532626085dd5d7f8c9562ae5a9314b436ae339378accdd6598559ef7f89b3c26d27a99
                 ]) (by decide +kernel))
                 (br 148
                  (chk 8 2 1 1 4 15 (p512 [
  0xd29cc987f24eae9b8792d43c5dad45aa065589bb0cab828ab8cec32aebe8d10382cd4ef89bfc528b1818589eaeb67889aad2b14d8652c52e0655bf461c857b17,
  0x8f135584994a3f5646727f2723e19f4b2ae6e57e569ac4d87051264acb929c95a667114d7f619562c4969fc96bf4ef5d851d830309babd2d374b53b8f8c3908f,
  0x59c4c0a77344dd6a753cb5a2d9e22653b0459a742354ea7af444e8e68a9eb1498a7a04931023693ab109d58a354a276d34f53752cfd22a59caca5a564d5199ba,
  0x4b93a53c9cb1c7e1a14a58b461eeb15686b0c4650d5acab4d5ee77cac25c932cc558cec30c32aed633a4f337bc4c4e936172a753cd158a3e12a
                  ]) (by decide +kernel))
                  (chk 9 4 2 1 4 15 (p512 [
  0x5c0cef212399267a9a617eab07375882bacd3849eab127ca62c6076b8b91f30c8f8bba9aaa99c4c2acb1226273b1178297f03015e2c5dccd7b56e3e9dd5dff35,
  0x13176fd46656ab82cec4ed5d9f9ab5bed6d3856ed7130cfb596aeb9389bc0caf99e81dae56186bfcdcae8a5cdc6d2f6d7138c96b40c9b4ad3b8f8ab0fec333c4,
  0xbd12d86ac5fe2ca2349b96a920d24699caac4e32bd075c5d1f1fe8bcae7a47e2a244ff654489736196ac48197a7f8a69f22615e75b4c469a657a2b139689325b,
  0xa7eb0c8b284ab82cb52189882c0d1754c414bf5d93323ec343d3659d56112ab262bd262a529a87d44ef29dae56ff087bd562117033ad7a2d4bb0585575789a06,
  0xe27c612c65a4de635926eaea9643cbf81a5661d357b1704daf53d414674de3e4245a8c745d215ed34b12af651364c62f0325a52962bb99843d7180cc45496211,
  0xdefe6755845b3cb920a81b0d4a21e8aa6296833c3d0da6bac9ba5626e6f51e5a1d68199c698fe539ec1481b0d622073716b93a3e95cf42acb14993f2d105b5af,
  0xa3c0d0fab947b5cf526224b32931355cac95858c35a2a78e62cc338b95a9629724d864f93f1a72b0acb45fa69c4d56a3cb48c94e52d864f9192344ae326993d4,
  0x8660d5c6743c61a9675a2a172c313e8c96aeb43e7b270eb9e95349c4ea954715f61a4f3d8c9138fcdc49dd689a324f46531c4f5725262629dad8621e5cd25190,
  0x1
                  ]) (by decide +kernel))
                 )
                )
               )
               (br 126
                (br 56
                 (br 130
                  (chk 7 2 1 1 4 14 (p512 [
  0xf9489f489125544fd479493faad842fb3f33e524fcd29127f5116b5999f3711a8b8bd4993f3b8ca7468a5421659cacfb14dce3ec8cd5d3e1035fb9ced31d1aa1,
  0x4d8e75391330c69469663caf4b90938c9494b53e2055e1bcbfa4c9f599f49b95117aa4cde327f972890b31da379f49f5c9192e4ca29cb92f49f39a4449d1
                  ]) (by decide +kernel))
                  (br 124
                   (chk 6 4 2 1 3 11 (p512 [
  0xa34d3e9d0654e9026083cd8652848aaaa454a76624c53ec50a92ecca0d2cf39c81234ce950535f9025988bcac737390b40d3e0a633a26bf31c255ce89aed1aa1,
  0x4cc63913298cebd11
                   ]) (by decide +kernel))
                   (chk 9 3 2 2 6 17 (p512 [
  0x7aa424ced549725eacc6190f47eae7b91aa7438931a6618a62f4ed34eae1f6c37ba9c4eaccf20c54b8da60b0c7390f216f7619035719c8d0ca7691a54b3d2b29,
  0xcc69b28e60ea2cdda73a7473a4526314b2c6436966912a57a39cbb4686197659c64f56784c632136670fe66c31525e99f0b256b37b87f8859dac34b93b4c50d6,
  0x9f8c467a2461927558c89333c54942532b66099e9bdae6a09713e511f4a6ab8fb284cf51405ee27667bb4e721e7b901134f58bcd50e4aa043ecb30c4ea5c8de2,
  0x89f26d129d3487694ccf344859da67dac275da2fa208ba9d2a57a3d45eda4a13aafc6797af70da67a1c738fb3dd7a9f0bb3ed7e2759e2edda5ea34a335186688,
  0x5674ac30bdc87ad280a174bab8a131cbd18e81a6642cfb7b9014c4a189a741957ab911a284f54e89d5c88d0ca9d2e8e6e21749b9ceaf202a9262b912e25e027a,
  0x74b3bcf74fcc53b1d10bb88d209468a75371765e9a45f95e5e8bd30ea7718e82fd3b711a5da2fc2293434e3aaf3b4bb13f7693ea128a344689d209133dca647,
  0x6f315482fdda5127c395083e9a610a4c9f09f30cfabe9d54d136a58b954e5630ccf52c9789d44145daa10c8bfcc3226935e82ea4c69768c32f4353d4a13a869a,
  0x2866239b8898a744657298a7cc0aa5093489316630cb398a743aaa473a2e85a84a2ed07bacca7768b92bcf7127130b349881ae53e514483ad243485d968bd5ca,
  0x191899ce8790fa6bfc54a260a2892ce1644c80c2ce79dcb51913f170c71732d4242e49d2e88b312626393a750d330e7e22f3f2865a598bd13b8ca7495
                   ]) (by decide +kernel))
                  )
                 )
                 (br 51
                  (br 133
                   (chk 7 3 1 1 3 13 (p512 [
  0xf3b1f64387f9db135665a8e889cb527475ef3315d639ea809a63157a234bd315ce2f4f92cc57a267f9eb5755cdc1f681245ea39d2b55d1f12240bd455b152b29,
  0x39fe3463e0df575864f2d060b9ca52ad425245da4f534ae2654d4f2a6a7dfd57438f51eb2744c559a260a85ef351ea3b51796a0aa49138ea3e2564e49d1d4b6a,
  0x1430539c6
                   ]) (by decide +kernel))
                   (br 157
                    (chk 8 3 2 1 4 17 (p512 [
  0x61ff0f44d1d06f20c795ca444fe528127a5ec04ba43cff0f9476ba99d5cfb7baac59a2e2ced63fd291ce94aecbd14f8ca1eb381889a4c8ca264aaec4aaae66cf,
  0x275749bfc2e662808bb8b94913a59c649b12ba49518c9197da9421d765ea360a3045dc5c76937192ff1f9eb9c30a3244d0f76887cf5294654e7d87faec95acef,
  0x577c89bc650f47e0a87151828bb315f24171217b033ec5caec5db1eff17056e26d347d0523f6b55d7623ebb4b8bb538c747d3634cf75e9134145d98eed2f44b6,
  0xaa88b1943c89a1e17313bf85293a93ae4a1b291a2ee3a2ed8eed11d44cf73784ac0d132bbe44f632469761db1310f4a663
                    ]) (by decide +kernel))
                    (br 85
                     (chk 8 3 2 2 4 15 (p512 [
  0xd44ca99f7371f6b3cf4b34fed64ceae21e57cd489d7d3f53482a1f5747657270ff5daa67da7e2453f2e8e66793d14afb0fb4f61e7f933678fb31e7e5d1ceff17,
  0x90544d2e2bf133ee6e43dce2fdee43d332bf137f88997f0f3dc89bfd5220aff5d97b4ce7e24ca956c8e95f54ecb13166f72eeaf2b25244df28e93f7383ee634,
  0x870f2ec7fa3b133ec30e1e679f6464cf3e4a4c4cfb54bdcbb96521e44d1943a9aa92bd6f999337dcfc7f96b27f1d20a9a9335f98aff54e2644d0539df7370e63,
  0x12a9e8f92528ca1cc24c4871362ddfd
                     ]) (by decide +kernel))
                     (chk 9 4 2 2 4 17 (p512 [
  0x989ec9d2d4cd523b4f939d42bb11956e662f4c37da9c5caa2809195492d5094f14f3f7d93f56cc735a4c8187699f333ed2a545534de2614a4e9747343a2eff17,
  0xe4ff232bd5387f4cd9e4ac874cc768e75099e7ccf5131292e577030b681cfd26112a7a6a465524b50550aec9592a9ea9c81c4c89b1d162a43fa264f4f59a9199,
  0x162a71f0bd8fa535718647e7a2a5ef334d9052fce714a5c8e643d4e4bb0c18a669b0e7416068498e94aee56ff1ce1ccfb6995920a50cd439d72949fe7ccf5763,
  0xe561644331c9b9fc6495c244a58250c3c529724653a2759f1382a4c34e668f868a2653c7c9e873afd5224d4253ccd7607aaa4a15fa7a84ccc2763a29e6ea9c4d,
  0xcbb39c87a27577c8bb30c8fa530334c89bee0a8713a68893a7b194ad09948878eb138e88134df24645d9ea4aca49d6789b4247d92b5fe1e3b6333d475ce30c55,
  0xd26c8b0b940d1f82cac93bed4a117032553d23a84d5e66e72329991622ca4a9a7acce52898bf29d3acf1139699e47dce136e733c39e66818bb67c651f94889b0,
  0x390f4e8f74d8bb2628b21e9b768549a6c57cccc476068f8959f6912067da9319828a92562dca481172809029d61841bec4dd7ea926c5d97ea11277d9869d4691,
  0x534a6ae43c8195b5fdae9f2b05b415f610d5d959194a4949371d2c24dbe6073f20a414fb0cd1d2ed2e29afb9493f43cfb40829c97b5bec82aa72b4ec9c44d4a5,
  0x538fe415
                     ]) (by decide +kernel))
                    )
                   )
                  )
                  (chk 8 4 2 1 3 13 (p512 [
  0x5aaeb98c88bbbc73bec4acfb24c7f0b578cf056953dc8597aaf4d9572ae8ca0b2b08cd950d1fc0c4394a3e92a4ad5982aec61bed4e55c4c5193ab0cf92f56729,
  0x867bd5c55f1e82ae47b9ea818c84face6e2e4bb44c44cf73d54a46dc42e62681d66631d0ee3dd2e4590f415fe22e8790f4f6ae3f4a92b40cfb988abb3d174ac9,
  0xf720b271a31f858af28450a0a7cdae2642d3b44c63a6f011ea5da6695a2681dae2f3517e68a26628972fdea7c846b0cbd10bab91396a7e39e56ff21ea5ae6921,
  0x42cc745e5a98d64898ff98a32bd1034087355cc73fe5a2273711363973551373edce61cf6330505d93f2d29be4938e75acc3958c34153b21f33105abc0e3e414,
  0xabc2c4b61f3145d3d24e
                  ]) (by decide +kernel))
                 )
                )
                (br 171
                 (chk 9 4 2 1 5 20 (p512 [
  0xdb0d03142969ce26d7e39d266708b4d98e5312643962206b15f8b6a3ae7053a594b67cb542bb99825d868b1625f942bb12e294b11175f4698a224e785a4e26ff,
  0x62ef85c4c2fd362ed0e4fd2647d0524c43d05529629b3391614b8f96b2d43c4fcdc8fa6e3f1166723e1ac8b9ba8f0321e86a4e1643c6289b2ec6794c0e7624c4,
  0x94c9d86162b31ce2ccbb338a6879d840be47cbdc3de3a14ec34098e9d99c818fc2f54e6896221c752557263a1b05498bb3e42e6024acd122d26af0eb96a8f1f1,
  0xa02e7172a113e43536459865cad422dd62f4b52853633c9f61cde173308b2cc82ca4baa383392941bad025c882aec409629496a8d206879ce82c6425cbb82a8e,
  0x21f97a338c363c650d49c2c52cbf818a63ddde4641c66a948b14de2b03485ce2d49bb3cbd4545cb9e3a40c19606e74b5f2434c32f4298af2f5037ba3481a928c,
  0x9a6c7c97aac8de58acc5e9ce4f8bd2c48133c0c27d2e27c7e338d12d4b1328f53e44399d023dc7f40d722d4a545b0e6e4b49395ec74ec628c35c98f2b11d4b57,
  0x588289b2928e87e9719c8d4665a95b0d8e1669f23a14e5a95b0d7223e5cc14ef52d2d14a63d242f48d3166a9697f53e771994896cec20506b18683386e4f979a,
  0xd58cbb1622c61a5cc0d2626c2bd0f40972930eb82aeea61f258972e7598b527eb94dc368b59486757d02253055cc3c949ea7ca5b1f61cac5fd1f3be6a90a4e9,
  0x5f8bd345761024fb3cbd499192e56647d194d88d33cb11195d94e58926810fab933c0c1ad295d9669b9364d52923b2722c9b33b0c53972868a54dcb9459362e5,
  0x1530b3739f22cc931fd2c29ac64fc7c19d065993e2ccd149c9c21a82ced4e
                 ]) (by decide +kernel))
                 (chk 9 3 2 2 5 16 (p512 [
  0xa45499bfc8114f4edf65aa0a20abb8fa1e2c64e4545296a87bfc8133dfe424ad1f3e49095e5a99ed108eb0ed6b93165219e58a7c4de52a4929525f682dae1b0b,
  0x91fb698a1e4c526e18658b1cff46d24bd8a8c32f4b124ef5257591f282a025262a3ee5621f6756459e9315bf97ac720ab91f240696ff9696d4ac878c758d263,
  0x90a562ff21436a619cbd99a6c4b84bc3d33414ce937d88b9865ec856b52c1431747642b5853a5cb48e9f2bf25a95a77055d882aec878bb5f9ee8299e06ff2d25,
  0xa029a847d62678b12d4a70d9ed46d64349b23a90a02eb1519691790bec0bb3ed03a8c35633bbfc144d94b20b2bb58a6bf8972349f5fd5f0a53befe5ea2c98a5a,
  0x12133a0643495a42f73bd9e5e891315f3291f21eb0f435d621e6194c677b91f4a50d1874b81c746192b4ed8e3f88d409379397230c2998e50902f949c47e7696,
  0x10f86bad031212c4819f77f33b0c9088780af48aa2e49d3363862c550245c812ecc33aefe45c30df6c7135759165f9f661a04cef9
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
  (br 145
   (br 85
    (br 91
     (chk 9 4 3 2 4 20 (p512 [
  0x85d27590a3fe571d142688be8d4cc14a0885ccc82a651780917988a7ccc994c537888a3177012165dc2487c5e8643cff52543958d32bc88a1257bacbf45e4af9,
  0x232584a64868b32bca33fd4a1fe87ba542234a31a23450e9b10b4d94626c8d28d0e835a83a46aaabad0f3fc2e53774cae124250f3ae2e202d31b45f2bceb2ec2,
  0xef1468e88354a5aff2b248c061a214879de80d4c52d3321441aee82ff8b885314e91d67493701888cf474ff24274cdc4e91a86c04508a12896683153475d251a,
  0xba434dfea9c8474c961619f011024ec747794d3a602949e4a58ff4069a42e87210f5405d325878a7c8452a7b013d480a7a13c3777bfc67a8e363a50b14b90922,
  0xe85c6e862968723b3d0b545d4a46aec4053dada871b9cbfc2d50650a1223a830bb4cc85a0c5c4c6525ee3b097f8d1314853ae22a30d39089caecd39ea66a888e,
  0xe3bd3d4849d2b49b5a8429772152e120765c9074b17aa0aa44ec7452aedd256cab8bf3d54bd19dc53e831717aa0cfc8b96aef8d9172165b2fc67a16732ee1cd9,
  0x55e10a5092246a92eb4059e15a9b88c244e90f52887c057a2fca5889370bf87a23013d682202e92fd4b252f51d6869eb0946c5c2a696235762b66988d5dd062,
  0xb5878d12ee164a492bad3f779212d602cf11a528912371a4950a24a85af4a534474ad5361cceb16a0b24dc2e1ee916b212bddf1120250c7497b012cd2b3d61e4,
  0x8da1d0110e454a599327d1c74cddd6ef1ea8088ea034122a8ed0d294cdd224a7aaae93d0533a5c3c4b61e75a52528a1c3cef80c844e942af068c74
     ]) (by decide +kernel))
     (br 146
      (chk 9 5 3 3 5 20 (p512 [
  0x634c2a57e9ebb489a74c521288c754627c4ec25014748098b1115e2767f131a65098e62c5d324dc42a6e4cb149fa6c316228aa2e9f1ef0b5684caec9f2be9ef9,
  0xe858942ae98d534c54e8fb33d5a276530b47612404639632d1d258c3c80ccc8ebdc19e3d1b5ee778f7769d69b048c2eba5dab50988a6427ceb4da5618ea9cfcf,
  0xcf1a2ed868ed1db0b3ec679db0d1f6c389858bbc4fdf67ab0c5da1aed8b8793447b99e6f20463bb4bb0b18599e65d83a083cbd5870f1df0d2167b8f758943138,
  0x922bd84c442d479504e94049aaba33cb57498a80a744a93a7b9626d15e779ef2d19ead122ed8585a98f0b1ea76b3c9ac04c511b33cf780b0e1e2674d4b529202,
  0xa59aba76d5c96a2a9f966246027b1d69fd0d3e16276bbc2157e5a96262bdd4653c9f25a5756385bbc58ab2a889b25531ae848946533b4e63037d4fbdd5a42c4f,
  0x6a7f4355c345de809ed2a2c46199e3a6170113f3dbbc42d7a76bad362f4409225892a244b1257268511d2f4ed4285e9da859ba52a917a8092d4ad75ee1eec510,
  0xbab4409628982b49d286322e49554a62fb34c7bbbdda20491202a91425abbc58a0c5096a3a9db19678b12e4c7434f54263aa3059c34e985a025e9195f90121e9,
  0x3ae9115779ea3bc245df4b44d7a4350b27c77a9e4ed1b3adf62ce1a910fb48ae44dcc5da43cef3b59e17e226673ad225c94298bb487bd5ee0a2314ef5ebecf58,
  0xbdceb34d3e4f426e5a9ea1ab121b290f73bd629d67887c04f58b8bb0b14259142b3c2a59e588c35ea6c604797b9d669a1a84a7c849068c833d625ea0c8185a76,
  0x3dc7aa12464f54fa9e758bd77a030b122505314aa1a50bb427d3f7d9de7ac5c858b177a1280b3c879767b9de26d092e57a8690d6184f17a4e
      ]) (by decide +kernel))
      c0_sub_0
     )
    )
    (br 91
     (br 152
      (chk 9 3 2 2 4 21 (p512 [
  0x7a82b377ca44f51d83a5e4be72266bb13645d427a95b39424add0d2f7f8ff11181a6caaa66eb17b1d9b862a84bf0ebbda2e73ab737928aac251722f4343e52f9,
  0xec74a9a929cf4b8192550cf54ae122ec9b29a84bfe663d64e22ef5173038d9110ae99afd1733c2fe4a2757262c244dbd5d6444e71e44da1eeb22229a8c9da0c8,
  0x406b69999f1b10967bae6e0e2689864cd468d2147589e779fe3fd861cdceb10b530e36aea5a3ad0399c444688316b7b58a22bb86a6c619490d3494c5ababaa8c,
  0x87b84c0d0f11a4290f2d582314f5404e950ceac37f9032ec77a7aadb9caba868c9decf2ea5ed4340d0fa690ec38d8b530d03426223fcb32124ee22ac9cf03222,
  0x969af42c63695b0e2e52c51bad2b166848b390c6c166e94657ebd67829a8cb31a6ff0793ab0e3a3fd031ad0f186b352a7441d9e2028ead4d117a46c242d4d18e,
  0x74f842962998d154a346199756ee2af8ef9da7e3a266bf33c5f99e1d5ce8b8b575c0499c1c8d96675bbe230d10d3c8c3aa9094ecf5276b1a097a1a7411414855,
  0x75671b1337fa228b9ea778f539c51c0e3614667c6d51147219d854af45f9ce509a67f10967a8dd7370654296a469650a367d3477c95523fd5a1d7a54b4ff2d51,
  0x81a03739e92755c2e5019ea5a8e91ab2a8c67aee862948e91aa327e660d12d5a68bbfd111a254c3eb61524faee73d6c1ecfe5dd0d863bcbd294819df1124a61c,
  0x51835b4ca097abb4ae122e414d43a5a8c5c8fea92965da0c1ae969f61bfc27d7a9699e4b517888a3528ad21c8897b0920228d8a568442f612b9b2843bfd0727c,
  0x5ea06eb56d2b0eb5ec5d1d07b8ea1e2b67ba591f486768b8b50b17aa028d3143d879418d13d51aa15d90310141aed4b
      ]) (by decide +kernel))
      c0_sub_1
     )
     (br 146
      c0_sub_2
      c0_sub_3
     )
    )
   )
   (br 151
    (br 125
     (br 97
      c0_sub_4
      c0_sub_5
     )
     (br 133
      c0_sub_6
      c0_sub_7
     )
    )
    (br 160
     (br 146
      c0_sub_8
      c0_sub_9
     )
     (br 141
      c0_sub_10
      c0_sub_11
     )
    )
   )
  )

private theorem solve_goal : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro r hr108_hyp hr114_hyp hmid_hyp hb101_hyp hr107_hyp h3 h15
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
  apply main_closed_0 c hn
  · intro x hx hbx
    rcases init_r_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr114 | xr107 | xr217
    · dsimp only at xr108; subst xr108; exact hr108_hyp
    · dsimp only at xr114; subst xr114; exact hr114_hyp
    · dsimp only at xr107; subst xr107; exact hr107_hyp
    · dsimp only at xr217; subst xr217; simp [c]
  · intro x hx hbx
    rcases init_b_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb101
    · dsimp only at hlo hhi; simp only [c, show x < 217 by omega, dite_true]; exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at xb101; subst xb101; exact hb101_hyp

end OMA.W315_114_H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := OMA.W315_114_H2.solve_goal
