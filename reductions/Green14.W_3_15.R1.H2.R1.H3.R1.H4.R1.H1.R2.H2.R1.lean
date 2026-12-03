import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2

-- Reduction Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H2.R1 of step Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H2
-- Credit: @Goodideax, building on reduction R2 by @Egor-971 (@Genbox, @minimumnz)

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool, c 108 = true → c 121 = true → c 217 = false →
    (∀ p : ℕ, 108 < p → p < 121 → c p = false) →
    ((c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = false ∧ c 107 = true ∧ c 122 = false ∧ c 124 = false ∧ c 126 = false) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = false ∧ c 126 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = false ∧ c 107 = true ∧ c 122 = false ∧ c 124 = false ∧ c 126 = true)) →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H2 : Prop :=
  ∀ c : ℕ → Bool, c 108 = true → c 121 = true → c 217 = false →
    (∀ p : ℕ, 108 < p → p < 121 → c p = false) →
    ((c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = false ∧ c 107 = false) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = true ∧ c 122 = true)) →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2.H2 := by
  intro p1 p2 c hc108 hc121 hc217 hgap hdisj
  rcases hdisj with ⟨hk0_0, hk0_1, hk0_2, hk0_3, hk0_4, hk0_5, hk0_6, hk0_7, hk0_8⟩ | ⟨hk1_0, hk1_1, hk1_2, hk1_3, hk1_4, hk1_5⟩ | ⟨hk2_0, hk2_1, hk2_2, hk2_3⟩ | ⟨hk3_0, hk3_1, hk3_2, hk3_3, hk3_4, hk3_5, hk3_6, hk3_7⟩ | ⟨hk4_0, hk4_1, hk4_2, hk4_3, hk4_4, hk4_5, hk4_6, hk4_7, hk4_8⟩
  · exact p1 c hc108 hc121 hc217 hgap (Or.inl ⟨hk0_0, hk0_1, hk0_2, hk0_3, hk0_4, hk0_5, hk0_6, hk0_7, hk0_8⟩)
  · exact p2 c hc108 hc121 hc217 hgap (Or.inl ⟨hk1_0, hk1_1, hk1_2, hk1_3, hk1_4, hk1_5⟩)
  · exact p2 c hc108 hc121 hc217 hgap (Or.inr (⟨hk2_0, hk2_1, hk2_2, hk2_3⟩))
  · exact p1 c hc108 hc121 hc217 hgap (Or.inr (Or.inl ⟨hk3_0, hk3_1, hk3_2, hk3_3, hk3_4, hk3_5, hk3_6, hk3_7⟩))
  · exact p1 c hc108 hc121 hc217 hgap (Or.inr (Or.inr (⟨hk4_0, hk4_1, hk4_2, hk4_3, hk4_4, hk4_5, hk4_6, hk4_7, hk4_8⟩)))

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1
