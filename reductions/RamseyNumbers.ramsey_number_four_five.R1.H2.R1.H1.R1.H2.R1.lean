import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1
import Mathlib.Data.Fintype.Card

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H2.R1
-- Credit: @Goodideax
/-!
Breaks the 1 <-> 2 neighbor symmetry in the minimum-degree-2 neighborhood regime H2
to enforce deg_L(1) <= deg_L(2), establishes the exact internal degree-sum law
sum_{v in L} deg_L(v) = 2 * (deg_L(1) + deg_L(2)) + sum_{x in M7} deg_M7(x)
together with evenness and 8 <= sum_{x in M7} deg_M7(x) <= 20 and crossing-edge
conservation across L x R, and partitions into 4 sharp structural sub-regimes.
-/

open RamseyNumbers SimpleGraph Finset
open scoped Classical

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1

private lemma bip_sum_comm {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (A W : Finset α) :
    (∑ a ∈ A, (W.filter (G.Adj a)).card) = ∑ w ∈ W, (A.filter (G.Adj w)).card := by
  calc ∑ a ∈ A, (W.filter (G.Adj a)).card
      = ∑ a ∈ A, ∑ w ∈ W, if G.Adj a w then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_filter]
    _ = ∑ w ∈ W, ∑ a ∈ A, if G.Adj a w then 1 else 0 := Finset.sum_comm
    _ = ∑ w ∈ W, ∑ a ∈ A, if G.Adj w a then 1 else 0 := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => ?_
        by_cases h : G.Adj a w
        · simp [h, h.symm]
        · have h' : ¬ G.Adj w a := fun hwa => h hwa.symm
          simp [h, h']
    _ = ∑ w ∈ W, (A.filter (G.Adj w)).card := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.card_filter]

private def swap12 : Equiv.Perm (Fin 24) := Equiv.swap 1 2
private lemma swap12_self (w : Fin 24) : swap12 (swap12 w) = w := Equiv.swap_apply_self 1 2 w
private def embM7 : Fin 7 ↪ Fin 24 := ⟨fun i => ⟨3 + i.val, by omega⟩, fun i j h => by cases i; cases j; simp at h; exact Fin.ext h⟩

private lemma swap12_mem_L {v : Fin 24} :
    swap12 v ∈ Finset.univ.filter (fun x : Fin 24 => x.val < 10) ↔
    v ∈ Finset.univ.filter (fun x : Fin 24 => x.val < 10) := by
  revert v; decide

private lemma swap12_fix_M7 {x : Fin 24}
    (hx : x ∈ Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)) :
    swap12 x = x := by
  revert x hx; decide

private lemma swap12_fix_R {u : Fin 24}
    (hu : u ∈ Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)) :
    swap12 u = u := by
  revert u hu; decide

private lemma swap12_card_L (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] (v : Fin 24) :
    let L := Finset.univ.filter (fun x : Fin 24 => x.val < 10)
    (L.filter ((G.comap swap12).Adj v)).card = (L.filter (G.Adj (swap12 v))).card := by
  intro L
  have himg : (L.filter ((G.comap swap12).Adj v)).map swap12.toEmbedding = L.filter (G.Adj (swap12 v)) := by
    ext w
    simp only [Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨z, ⟨hzL, hadj⟩, rfl⟩
      exact ⟨(swap12_mem_L).mpr hzL, hadj⟩
    · rintro ⟨hwL, hadj⟩
      refine ⟨swap12 w, ⟨(swap12_mem_L).mpr hwL, ?_⟩, swap12_self w⟩
      change G.Adj (swap12 v) (swap12 (swap12 w))
      rwa [swap12_self w]
  rw [← himg, Finset.card_map]

private lemma d2_structural_laws (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hadj01 : G.Adj 0 1) (hadj02 : G.Adj 0 2) (hnadj12 : ¬ G.Adj 1 2)
    (hno0M7 : ∀ x ∈ Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10), ¬ G.Adj 0 x)
    (hcrossL : ∀ v ∈ Finset.univ.filter (fun v : Fin 24 => v.val < 10),
      2 ≤ ((Finset.univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter (G.Adj v)).card ∧
      ((Finset.univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v)
    (hdegM7 : ∀ x ∈ Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10),
      1 ≤ ((Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)).filter (G.Adj x)).card ∧
      ((Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)).filter (G.Adj x)).card ≤ 3) :
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    let s := ∑ v ∈ L, (L.filter (G.Adj v)).card
    let d1 := (L.filter (G.Adj 1)).card
    let d2 := (L.filter (G.Adj 2)).card
    let t := ∑ x ∈ M7, (M7.filter (G.Adj x)).card
    let c := ∑ u ∈ R, (L.filter (G.Adj u)).card
    s = 2 * (d1 + d2) + t ∧ (∃ m : ℕ, t = 2 * m) ∧ 8 ≤ t ∧ t ≤ 20 ∧ 60 ≤ s + c ∧ c ≤ 80 := by
  intro L M7 R s d1 d2 t c
  have hL_part : ({0, 1, 2} : Finset (Fin 24)) ∪ M7 = L := by decide
  have hL_dis : Disjoint ({0, 1, 2} : Finset (Fin 24)) M7 := by decide
  have hd0 : (L.filter (G.Adj 0)).card = 2 := by
    have hf0 : L.filter (G.Adj 0) = {1, 2} := by
      ext x
      rw [← hL_part, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx012 | hxM7, hadj⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx012 ⊢
          rcases hx012 with rfl | rfl | rfl
          · exact (G.irrefl hadj).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact (hno0M7 x hxM7 hadj).elim
      · intro hx12
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx12
        rcases hx12 with rfl | rfl
        · exact ⟨Or.inl (by decide), hadj01⟩
        · exact ⟨Or.inl (by decide), hadj02⟩
    rw [hf0]; decide
  have hd1_eq : d1 = 1 + (M7.filter (G.Adj 1)).card := by
    dsimp only [d1]
    rw [← hL_part, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hL_dis)]
    have hf1 : ({0, 1, 2} : Finset (Fin 24)).filter (G.Adj 1) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hadj⟩
        · rfl
        · exact (G.irrefl hadj).elim
        · exact (hnadj12 hadj).elim
      · rintro rfl; exact ⟨Or.inl rfl, hadj01.symm⟩
    rw [hf1, Finset.card_singleton]
  have hd2_eq : d2 = 1 + (M7.filter (G.Adj 2)).card := by
    dsimp only [d2]
    rw [← hL_part, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hL_dis)]
    have hf2 : ({0, 1, 2} : Finset (Fin 24)).filter (G.Adj 2) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hadj⟩
        · rfl
        · exact (hnadj12 hadj.symm).elim
        · exact (G.irrefl hadj).elim
      · rintro rfl; exact ⟨Or.inl rfl, hadj02.symm⟩
    rw [hf2, Finset.card_singleton]
  have hsumL_M7 : ∑ x ∈ M7, (L.filter (G.Adj x)).card =
      (M7.filter (G.Adj 1)).card + (M7.filter (G.Adj 2)).card + t := by
    have hsplit_x : ∀ x ∈ M7, (L.filter (G.Adj x)).card =
        (({1, 2} : Finset (Fin 24)).filter (G.Adj x)).card + (M7.filter (G.Adj x)).card := by
      intro x hx
      rw [← hL_part, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hL_dis)]
      have hno0 : ¬ G.Adj x 0 := fun h => hno0M7 x hx h.symm
      have hf012 : ({0, 1, 2} : Finset (Fin 24)).filter (G.Adj x) = ({1, 2} : Finset (Fin 24)).filter (G.Adj x) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hadj⟩
          · exact (hno0 hadj).elim
          · exact ⟨Or.inl rfl, hadj⟩
          · exact ⟨Or.inr rfl, hadj⟩
        · rintro ⟨rfl | rfl, hadj⟩
          · exact ⟨Or.inr (Or.inl rfl), hadj⟩
          · exact ⟨Or.inr (Or.inr rfl), hadj⟩
      rw [hf012]
    have hsum_split : ∑ x ∈ M7, (L.filter (G.Adj x)).card =
        (∑ x ∈ M7, (({1, 2} : Finset (Fin 24)).filter (G.Adj x)).card) + t := by
      dsimp only [t]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hsplit_x
    have hbip := bip_sum_comm G ({1, 2} : Finset (Fin 24)) M7
    have h12 : ∑ a ∈ ({1, 2} : Finset (Fin 24)), (M7.filter (G.Adj a)).card =
        (M7.filter (G.Adj 1)).card + (M7.filter (G.Adj 2)).card := by
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have hs_eq : s = 2 * (d1 + d2) + t := by
    have hsum_u : s = (L.filter (G.Adj 0)).card + d1 + d2 + ∑ x ∈ M7, (L.filter (G.Adj x)).card := by
      dsimp only [s, d1, d2]
      rw [← hL_part, Finset.sum_union hL_dis, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    omega
  have hmapM7 : Finset.univ.map embM7 = M7 := by decide
  let Q7 := G.comap embM7
  have hQ7deg_eq (i : Fin 7) : (M7.filter (G.Adj (embM7 i))).card = Q7.degree i := by
    rw [← Q7.card_neighborFinset_eq_degree]
    have hm : (Q7.neighborFinset i).map embM7 = M7.filter (G.Adj (embM7 i)) := by
      ext v; simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Q7, SimpleGraph.comap_adj]
      constructor
      · rintro ⟨j, hij, rfl⟩; rw [← hmapM7]; exact ⟨Finset.mem_map_of_mem embM7 (Finset.mem_univ j), hij⟩
      · rintro ⟨hvM, hadj⟩; rw [← hmapM7] at hvM; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hvM; exact ⟨j, hadj, rfl⟩
    rw [← hm, Finset.card_map]
  have heven7 : t = 2 * Q7.edgeFinset.card := by
    have heq7 : t = ∑ i : Fin 7, Q7.degree i := by
      dsimp only [t]; rw [← hmapM7, Finset.sum_map]; exact Finset.sum_congr rfl fun i _ => hQ7deg_eq i
    rw [heq7]; exact Q7.sum_degrees_eq_twice_card_edges
  have hc7 : M7.card = 7 := by decide
  have ht_ge7 : 7 ≤ t := by
    calc 7 = ∑ _x ∈ M7, 1 := by rw [Finset.sum_const, hc7]; rfl
      _ ≤ t := Finset.sum_le_sum fun x hx => (hdegM7 x hx).1
  have ht_le21 : t ≤ 21 := by
    calc t ≤ ∑ _x ∈ M7, 3 := Finset.sum_le_sum fun x hx => (hdegM7 x hx).2
      _ = 21 := by rw [Finset.sum_const, hc7]; rfl
  have hLR_union : L ∪ R = Finset.univ := by decide
  have hLR_dis : Disjoint L R := by decide
  have hdeg_split (v : Fin 24) : G.degree v = (L.filter (G.Adj v)).card + (R.filter (G.Adj v)).card := by
    rw [← G.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset v = (L ∪ R).filter (G.Adj v) := by
      rw [hLR_union]; ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [hnf, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hLR_dis)]
  have hc_eq : c = ∑ v ∈ L, (R.filter (G.Adj v)).card := (bip_sum_comm G L R).symm
  have hcL10 : L.card = 10 := by decide
  have h60 : 60 ≤ s + c := by
    rw [hc_eq]
    have hsum_deg : s + ∑ v ∈ L, (R.filter (G.Adj v)).card = ∑ v ∈ L, G.degree v := by
      dsimp only [s]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => (hdeg_split v).symm
    rw [hsum_deg]
    calc 60 = ∑ _v ∈ L, 6 := by rw [Finset.sum_const, hcL10]; rfl
      _ ≤ ∑ v ∈ L, G.degree v := Finset.sum_le_sum fun v hv => (hcrossL v hv).2.2
  have hc80 : c ≤ 80 := by
    rw [hc_eq]
    calc ∑ v ∈ L, (R.filter (G.Adj v)).card
        ≤ ∑ _v ∈ L, 8 := Finset.sum_le_sum fun v hv => (hcrossL v hv).2.1
      _ = 80 := by rw [Finset.sum_const, hcL10]; rfl
  exact ⟨hs_eq, ⟨Q7.edgeFinset.card, heven7⟩, by omega, by omega, h60, hc80⟩

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (L.filter (G.Adj 1)).card ≤ (L.filter (G.Adj 2)).card →
    (∀ v ∈ L, 2 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (4 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (let s := ∑ v ∈ L, (L.filter (G.Adj v)).card; let t := ∑ x ∈ M7, (M7.filter (G.Adj x)).card; let c := ∑ u ∈ R, (L.filter (G.Adj u)).card; (s = 20 ∨ s = 22) ∧ s = 2 * ((L.filter (G.Adj 1)).card + (L.filter (G.Adj 2)).card) + t ∧ 8 ≤ t ∧ t ≤ 14 ∧ 38 ≤ c ∧ c ≤ 80) →
    False

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (L.filter (G.Adj 1)).card ≤ (L.filter (G.Adj 2)).card →
    (∀ v ∈ L, 2 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (4 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (let t := ∑ x ∈ M7, (M7.filter (G.Adj x)).card; let c := ∑ u ∈ R, (L.filter (G.Adj u)).card; (∑ v ∈ L, (L.filter (G.Adj v)).card) = 24 ∧ 2 * ((L.filter (G.Adj 1)).card + (L.filter (G.Adj 2)).card) + t = 24 ∧ 8 ≤ t ∧ t ≤ 16 ∧ 36 ≤ c ∧ c ≤ 80) →
    False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (L.filter (G.Adj 1)).card ≤ (L.filter (G.Adj 2)).card →
    (∀ v ∈ L, 2 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (4 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (let t := ∑ x ∈ M7, (M7.filter (G.Adj x)).card; let c := ∑ u ∈ R, (L.filter (G.Adj u)).card; (∑ v ∈ L, (L.filter (G.Adj v)).card) = 26 ∧ 2 * ((L.filter (G.Adj 1)).card + (L.filter (G.Adj 2)).card) + t = 26 ∧ 10 ≤ t ∧ t ≤ 18 ∧ 34 ≤ c ∧ c ≤ 80) →
    False

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (L.filter (G.Adj 1)).card ≤ (L.filter (G.Adj 2)).card →
    (∀ v ∈ L, 2 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (4 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (let t := ∑ x ∈ M7, (M7.filter (G.Adj x)).card; let c := ∑ u ∈ R, (L.filter (G.Adj u)).card; (∑ v ∈ L, (L.filter (G.Adj v)).card) = 28 ∧ 2 * ((L.filter (G.Adj 1)).card + (L.filter (G.Adj 2)).card) + t = 28 ∧ 12 ≤ t ∧ t ≤ 20 ∧ 32 ≤ c ∧ c ≤ 80) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1.H2
  suffices hnorm : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
      G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
      let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
      let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
      let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
      (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
      (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
      G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
      (L.filter (G.Adj 1)).card ≤ (L.filter (G.Adj 2)).card →
      (∀ v ∈ L, 2 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
      (4 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
      (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
      (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
      (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
      (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
        7 ≤ G.degree u ∧ G.degree u ≤ 13) →
      (let s := ∑ v ∈ L, (L.filter (G.Adj v)).card; s = 20 ∨ s = 22 ∨ s = 24 ∨ s = 26 ∨ s = 28) → False by
    intro G _ hK4 hI5 L M7 R noTriL outR hadj01 hadj02 hnadj12 hno0M7 hdegL hdegR0 hcrossL hdegM7 hdegR hcrossR hs_cond
    by_cases hle12 : (L.filter (G.Adj 1)).card ≤ (L.filter (G.Adj 2)).card
    · exact @hnorm G _ hK4 hI5 noTriL outR hadj01 hadj02 hnadj12 hno0M7 hle12 hdegL hdegR0 hcrossL hdegM7 hdegR hcrossR hs_cond
    · let G' : SimpleGraph (Fin 24) := G.comap swap12
      have hG'_K4 : G'.CliqueFree 4 := by
        intro S ⟨hp, hc⟩; apply hK4 (S.map swap12.toEmbedding); refine ⟨?_, by rw [Finset.card_map, hc]⟩
        intro x hx y hy hne; rw [Finset.mem_coe, Finset.mem_map] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy; exact hp ha hb (fun h => hne (congrArg swap12 h))
      have hG'_I5 : G'ᶜ.CliqueFree 5 := by
        intro S ⟨hp, hc⟩; apply hI5 (S.map swap12.toEmbedding); refine ⟨?_, by rw [Finset.card_map, hc]⟩
        intro x hx y hy hne; rw [Finset.mem_coe, Finset.mem_map] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
        have hab : a ≠ b := fun h => hne (congrArg swap12 h); exact ⟨hne, (G'.compl_adj a b).mp (hp ha hb hab) |>.2⟩
      have hG'_deg (v : Fin 24) : G'.degree v = G.degree (swap12 v) := by
        let iso : G' ≃g G := ⟨swap12, fun {_ _} => Iff.rfl⟩; exact (iso.degree_eq v).symm
      have hG'_noTriL : ∀ S ⊆ L, ¬ G'.IsNClique 3 S := by
        intro S hSL ⟨hp, hc⟩; apply noTriL (S.map swap12.toEmbedding)
        · intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx; exact (swap12_mem_L).mpr (hSL ha)
        · refine ⟨?_, by rw [Finset.card_map, hc]⟩; intro x hx y hy hne
          rw [Finset.mem_coe, Finset.mem_map] at hx hy; obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
          exact hp ha hb (fun h => hne (congrArg swap12 h))
      have hG'_outR : ∀ S ⊆ R, ¬ G'ᶜ.IsNClique 4 S := by
        intro S hSR ⟨hp, hc⟩; apply outR S hSR; refine ⟨?_, hc⟩; intro x hx y hy hne
        have h1x := swap12_fix_R (hSR hx); have h2y := swap12_fix_R (hSR hy)
        have hc' := (G'.compl_adj x y).mp (hp hx hy hne); rw [G.compl_adj]; refine ⟨hne, fun hadj => hc'.2 ?_⟩
        change G.Adj (swap12 x) (swap12 y); rwa [h1x, h2y]
      have hsw0 : swap12 0 = 0 := by decide
      have hsw1 : swap12 1 = 2 := by decide
      have hsw2 : swap12 2 = 1 := by decide
      have hadj01' : G'.Adj 0 1 := by change G.Adj (swap12 0) (swap12 1); rwa [hsw0, hsw1]
      have hadj02' : G'.Adj 0 2 := by change G.Adj (swap12 0) (swap12 2); rwa [hsw0, hsw2]
      have hnadj12' : ¬ G'.Adj 1 2 := by change ¬ G.Adj (swap12 1) (swap12 2); rw [hsw1, hsw2]; exact fun h => hnadj12 h.symm
      have hno0M7' : ∀ x ∈ M7, ¬ G'.Adj 0 x := by
        intro x hx; change ¬ G.Adj (swap12 0) (swap12 x); rw [hsw0, swap12_fix_M7 hx]; exact hno0M7 x hx
      have hle12' : (L.filter (G'.Adj 1)).card ≤ (L.filter (G'.Adj 2)).card := by
        have c1 : (L.filter (G'.Adj 1)).card = (L.filter (G.Adj (swap12 1))).card := swap12_card_L G 1
        have c2 : (L.filter (G'.Adj 2)).card = (L.filter (G.Adj (swap12 2))).card := swap12_card_L G 2
        rw [c1, c2, hsw1, hsw2]; omega
      have hdegL' : ∀ v ∈ L, 2 ≤ (L.filter (G'.Adj v)).card ∧ (L.filter (G'.Adj v)).card ≤ 4 := by
        intro v hv; have cv := swap12_card_L G v; dsimp only at cv; rw [cv]; exact hdegL (swap12 v) ((swap12_mem_L).mpr hv)
      have hfiltR (v : Fin 24) : R.filter (G'.Adj v) = R.filter (G.Adj (swap12 v)) := by
        ext u; simp only [Finset.mem_filter]; refine and_congr_right fun hu => ?_
        change G.Adj (swap12 v) (swap12 u) ↔ G.Adj (swap12 v) u; rw [swap12_fix_R hu]
      have hdegR0' : 4 ≤ (R.filter (G'.Adj 0)).card ∧ (R.filter (G'.Adj 0)).card ≤ 8 := by
        rw [hfiltR 0, hsw0]; exact hdegR0
      have hcrossL' : ∀ v ∈ L, 2 ≤ (R.filter (G'.Adj v)).card ∧ (R.filter (G'.Adj v)).card ≤ 8 ∧ 6 ≤ G'.degree v := by
        intro v hv; rw [hfiltR v, hG'_deg v]; exact hcrossL (swap12 v) ((swap12_mem_L).mpr hv)
      have hdegM7' : ∀ x ∈ M7, 1 ≤ (M7.filter (G'.Adj x)).card ∧ (M7.filter (G'.Adj x)).card ≤ 3 := by
        intro x hx; have hfx : M7.filter (G'.Adj x) = M7.filter (G.Adj x) := by
          ext y; simp only [Finset.mem_filter]; refine and_congr_right fun hy => ?_
          change G.Adj (swap12 x) (swap12 y) ↔ G.Adj x y; rw [swap12_fix_M7 hx, swap12_fix_M7 hy]
        rw [hfx]; exact hdegM7 x hx
      have hdegR' : ∀ u ∈ R, 5 ≤ (R.filter (G'.Adj u)).card ∧ (R.filter (G'.Adj u)).card ≤ 8 := by
        intro u hu; rw [hfiltR u, swap12_fix_R hu]; exact hdegR u hu
      have hcrossR' : ∀ u ∈ R, 2 ≤ (L.filter (G'.Adj u)).card ∧ (L.filter (G'.Adj u)).card ≤ 8 ∧ 7 ≤ G'.degree u ∧ G'.degree u ≤ 13 := by
        intro u hu; have cu := swap12_card_L G u; dsimp only at cu; rw [cu, hG'_deg u, swap12_fix_R hu]; exact hcrossR u hu
      have hsum_eq : (∑ v ∈ L, (L.filter (G'.Adj v)).card) = ∑ v ∈ L, (L.filter (G.Adj v)).card := by
        have hbij : L.map swap12.toEmbedding = L := by
          ext w; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun ⟨z, hz, hw⟩ => hw ▸ (swap12_mem_L).mpr hz, fun hw => ⟨swap12 w, (swap12_mem_L).mpr hw, Equiv.swap_apply_self 1 2 w⟩⟩
        calc (∑ v ∈ L, (L.filter (G'.Adj v)).card)
            = ∑ v ∈ L, (L.filter (G.Adj (swap12 v))).card := Finset.sum_congr rfl fun v _ => swap12_card_L G v
          _ = ∑ v ∈ L.map swap12.toEmbedding, (L.filter (G.Adj v)).card := (Finset.sum_map L swap12.toEmbedding (fun v => (L.filter (G.Adj v)).card)).symm
          _ = ∑ v ∈ L, (L.filter (G.Adj v)).card := by rw [hbij]
      have hs_cond' := by rw [← hsum_eq] at hs_cond; exact hs_cond
      exact @hnorm G' _ hG'_K4 hG'_I5 hG'_noTriL hG'_outR hadj01' hadj02' hnadj12' hno0M7' hle12' hdegL' hdegR0' hcrossL' hdegM7' hdegR' hcrossR' hs_cond'
  intro G _ hK4 hI5 L M7 R noTriL outR hadj01 hadj02 hnadj12 hno0M7 hle12 hdegL hdegR0 hcrossL hdegM7 hdegR hcrossR hs_cond
  have hstr := d2_structural_laws G hadj01 hadj02 hnadj12 hno0M7 hcrossL hdegM7
  change (∑ v ∈ L, (L.filter (G.Adj v)).card) = 2 * ((L.filter (G.Adj 1)).card + (L.filter (G.Adj 2)).card) + (∑ x ∈ M7, (M7.filter (G.Adj x)).card) ∧ (∃ m : ℕ, (∑ x ∈ M7, (M7.filter (G.Adj x)).card) = 2 * m) ∧ 8 ≤ (∑ x ∈ M7, (M7.filter (G.Adj x)).card) ∧ (∑ x ∈ M7, (M7.filter (G.Adj x)).card) ≤ 20 ∧ 60 ≤ (∑ v ∈ L, (L.filter (G.Adj v)).card) + (∑ u ∈ R, (L.filter (G.Adj u)).card) ∧ (∑ u ∈ R, (L.filter (G.Adj u)).card) ≤ 80 at hstr
  obtain ⟨hs_law, ⟨m7, hm7_even⟩, ht_ge8, ht_le20, h60, hc80⟩ := hstr
  have hd1_b := hdegL 1 (by decide)
  have hd2_b := hdegL 2 (by decide)
  rcases hs_cond with h20 | h22 | h24 | h26 | h28
  · have hp : let s := ∑ v ∈ L, (L.filter (G.Adj v)).card; let t := ∑ x ∈ M7, (M7.filter (G.Adj x)).card; let c := ∑ u ∈ R, (L.filter (G.Adj u)).card; (s = 20 ∨ s = 22) ∧ s = 2 * ((L.filter (G.Adj 1)).card + (L.filter (G.Adj 2)).card) + t ∧ 8 ≤ t ∧ t ≤ 14 ∧ 38 ≤ c ∧ c ≤ 80 := ⟨Or.inl h20, hs_law, ht_ge8, by omega, by omega, hc80⟩
    exact @h1 G _ hK4 hI5 noTriL outR hadj01 hadj02 hnadj12 hno0M7 hle12 hdegL hdegR0 hcrossL hdegM7 hdegR hcrossR hp
  · have hp : let s := ∑ v ∈ L, (L.filter (G.Adj v)).card; let t := ∑ x ∈ M7, (M7.filter (G.Adj x)).card; let c := ∑ u ∈ R, (L.filter (G.Adj u)).card; (s = 20 ∨ s = 22) ∧ s = 2 * ((L.filter (G.Adj 1)).card + (L.filter (G.Adj 2)).card) + t ∧ 8 ≤ t ∧ t ≤ 14 ∧ 38 ≤ c ∧ c ≤ 80 := ⟨Or.inr h22, hs_law, ht_ge8, by omega, by omega, hc80⟩
    exact @h1 G _ hK4 hI5 noTriL outR hadj01 hadj02 hnadj12 hno0M7 hle12 hdegL hdegR0 hcrossL hdegM7 hdegR hcrossR hp
  · have hp : let t := ∑ x ∈ M7, (M7.filter (G.Adj x)).card; let c := ∑ u ∈ R, (L.filter (G.Adj u)).card; (∑ v ∈ L, (L.filter (G.Adj v)).card) = 24 ∧ 2 * ((L.filter (G.Adj 1)).card + (L.filter (G.Adj 2)).card) + t = 24 ∧ 8 ≤ t ∧ t ≤ 16 ∧ 36 ≤ c ∧ c ≤ 80 := ⟨h24, by omega, ht_ge8, by omega, by omega, hc80⟩
    exact @h2 G _ hK4 hI5 noTriL outR hadj01 hadj02 hnadj12 hno0M7 hle12 hdegL hdegR0 hcrossL hdegM7 hdegR hcrossR hp
  · have hp : let t := ∑ x ∈ M7, (M7.filter (G.Adj x)).card; let c := ∑ u ∈ R, (L.filter (G.Adj u)).card; (∑ v ∈ L, (L.filter (G.Adj v)).card) = 26 ∧ 2 * ((L.filter (G.Adj 1)).card + (L.filter (G.Adj 2)).card) + t = 26 ∧ 10 ≤ t ∧ t ≤ 18 ∧ 34 ≤ c ∧ c ≤ 80 := ⟨h26, by omega, by omega, by omega, by omega, hc80⟩
    exact @h3 G _ hK4 hI5 noTriL outR hadj01 hadj02 hnadj12 hno0M7 hle12 hdegL hdegR0 hcrossL hdegM7 hdegR hcrossR hp
  · have hp : let t := ∑ x ∈ M7, (M7.filter (G.Adj x)).card; let c := ∑ u ∈ R, (L.filter (G.Adj u)).card; (∑ v ∈ L, (L.filter (G.Adj v)).card) = 28 ∧ 2 * ((L.filter (G.Adj 1)).card + (L.filter (G.Adj 2)).card) + t = 28 ∧ 12 ≤ t ∧ t ≤ 20 ∧ 32 ≤ c ∧ c ≤ 80 := ⟨h28, by omega, by omega, ht_le20, by omega, hc80⟩
    exact @h4 G _ hK4 hI5 noTriL outR hadj01 hadj02 hnadj12 hno0M7 hle12 hdegL hdegR0 hcrossL hdegM7 hdegR hcrossR hp
end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1
