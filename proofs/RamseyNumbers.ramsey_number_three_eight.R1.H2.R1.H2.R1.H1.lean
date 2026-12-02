import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H2_R1

-- Proof of RamseyNumbers.ramsey_number_three_eight.R1.H2.R1.H2.R1.H1
-- Credit: @Goodideax

namespace OMA.ProofR38H1

open SimpleGraph Finset
open scoped Classical

private noncomputable def cn (G : SimpleGraph (Fin 27)) (v u : Fin 27) : ℕ :=
  (univ.filter fun w => G.Adj v w ∧ G.Adj u w).card

private lemma cn_iso {G J : SimpleGraph (Fin 27)} (φ : G ≃g J) (v u : Fin 27) :
    cn G v u = cn J (φ v) (φ u) := by
  unfold cn
  refine Finset.card_bij (fun w _ => φ w) ?_ ?_ ?_
  · intro w hw
    obtain ⟨_, hvw, huw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.map_adj_iff.mpr hvw, φ.map_adj_iff.mpr huw⟩
  · intro a _ b _ h
    exact φ.injective h
  · intro w' hw'
    obtain ⟨_, hvw', huw'⟩ := Finset.mem_filter.mp hw'
    refine ⟨φ.symm w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, φ.apply_symm_apply w'⟩
    · exact φ.map_adj_iff.mp (by simpa [φ.apply_symm_apply] using hvw')
    · exact φ.map_adj_iff.mp (by simpa [φ.apply_symm_apply] using huw')

private noncomputable def s1 (G : SimpleGraph (Fin 27)) (v : Fin 27) : ℕ :=
  ∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u), 2 ^ (5 * cn G v u)

private lemma s1_iso {G J : SimpleGraph (Fin 27)} (φ : G ≃g J) (v : Fin 27) :
    s1 G v = s1 J (φ v) := by
  unfold s1
  refine Finset.sum_bij (fun u _ => φ u) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨_, hne, hnadj⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.injective.ne hne, mt φ.map_adj_iff.mp hnadj⟩
  · intro a _ b _ h
    exact φ.injective h
  · intro u' hu'
    obtain ⟨_, hne', hnadj'⟩ := Finset.mem_filter.mp hu'
    refine ⟨φ.symm u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, φ.apply_symm_apply u'⟩
    · intro heq
      apply hne'
      simpa [heq] using (φ.apply_symm_apply u').symm
    · intro hadj
      apply hnadj'
      simpa [φ.apply_symm_apply] using φ.map_adj_iff.mpr hadj
  · intro u _
    rw [cn_iso φ v u]

private noncomputable def s2 (G : SimpleGraph (Fin 27)) (v : Fin 27) : ℕ :=
  ∑ u ∈ univ.filter (fun u => G.Adj v u), (s1 G u) ^ 2

private lemma s2_iso {G J : SimpleGraph (Fin 27)} (φ : G ≃g J) (v : Fin 27) :
    s2 G v = s2 J (φ v) := by
  unfold s2
  refine Finset.sum_bij (fun u _ => φ u) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨_, hadj⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.map_adj_iff.mpr hadj⟩
  · intro a _ b _ h
    exact φ.injective h
  · intro u' hu'
    obtain ⟨_, hadj'⟩ := Finset.mem_filter.mp hu'
    refine ⟨φ.symm u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply u'⟩
    exact φ.map_adj_iff.mp (by simpa [φ.apply_symm_apply] using hadj')
  · intro u _
    rw [s1_iso φ u]

private noncomputable def s3 (G : SimpleGraph (Fin 27)) (v : Fin 27) : ℕ :=
  ∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u), (s1 G u) ^ 3 * (cn G v u + 1)

private lemma s3_iso {G J : SimpleGraph (Fin 27)} (φ : G ≃g J) (v : Fin 27) :
    s3 G v = s3 J (φ v) := by
  unfold s3
  refine Finset.sum_bij (fun u _ => φ u) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨_, hne, hnadj⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.injective.ne hne, mt φ.map_adj_iff.mp hnadj⟩
  · intro a _ b _ h
    exact φ.injective h
  · intro u' hu'
    obtain ⟨_, hne', hnadj'⟩ := Finset.mem_filter.mp hu'
    refine ⟨φ.symm u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, φ.apply_symm_apply u'⟩
    · intro heq
      apply hne'
      simpa [heq] using (φ.apply_symm_apply u').symm
    · intro hadj
      apply hnadj'
      simpa [φ.apply_symm_apply] using φ.map_adj_iff.mpr hadj
  · intro u _
    rw [s1_iso φ u, cn_iso φ v u]

theorem solve : OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H2_R1.H1 := by
  rintro F rfl G J ⟨φ⟩
  change (∑ v : Fin 27, (s1 G v + 7) * (s2 G v + 3) * (s3 G v + 1)) =
    ∑ v : Fin 27, (s1 J v + 7) * (s2 J v + 3) * (s3 J v + 1)
  refine Fintype.sum_equiv φ.toEquiv _ _ (fun v => ?_)
  change (s1 G v + 7) * (s2 G v + 3) * (s3 G v + 1) =
    (s1 J (φ v) + 7) * (s2 J (φ v) + 3) * (s3 J (φ v) + 1)
  rw [s1_iso φ v, s2_iso φ v, s3_iso φ v]

end OMA.ProofR38H1

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H2_R1.H1 :=
  OMA.ProofR38H1.solve
