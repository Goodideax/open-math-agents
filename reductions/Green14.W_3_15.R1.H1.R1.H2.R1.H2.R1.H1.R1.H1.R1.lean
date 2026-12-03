import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Reduction Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @Goodideax

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    r (Fin.ofNat 217 101) = true →
    ((r (Fin.ofNat 217 135) = false ∧ r (Fin.ofNat 217 139) = false ∧ r (Fin.ofNat 217 146) = true)) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    r (Fin.ofNat 217 101) = true →
    ((r (Fin.ofNat 217 135) = false ∧ r (Fin.ofNat 217 139) = true)) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    r (Fin.ofNat 217 101) = true →
    (r (Fin.ofNat 217 135) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    r (Fin.ofNat 217 101) = true →
    ((r (Fin.ofNat 217 135) = false ∧ r (Fin.ofNat 217 139) = false ∧ r (Fin.ofNat 217 146) = false)) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro part1 part2 part3 part4 r hr108_hyp hr112_hyp hmid_hyp hr101_hyp noRed noBlue
  cases hp135 : r (Fin.ofNat 217 135) with
  | true =>
    exact part3 r hr108_hyp hr112_hyp hmid_hyp hr101_hyp (hp135) noRed noBlue
  | false =>
    cases hp139 : r (Fin.ofNat 217 139) with
    | true =>
      exact part2 r hr108_hyp hr112_hyp hmid_hyp hr101_hyp (⟨hp135, hp139⟩) noRed noBlue
    | false =>
      cases hp146 : r (Fin.ofNat 217 146) with
      | true =>
        exact part1 r hr108_hyp hr112_hyp hmid_hyp hr101_hyp (⟨hp135, hp139, hp146⟩) noRed noBlue
      | false =>
        exact part4 r hr108_hyp hr112_hyp hmid_hyp hr101_hyp (⟨hp135, hp139, hp146⟩) noRed noBlue

end OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
