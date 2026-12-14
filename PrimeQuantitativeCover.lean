module
public import PartnerWindow
public import DensityOneLowerAssembly

@[expose] public section

/-! # Finite exponential coverage from forward prime windows -/

namespace PrimeShifts

open Finset Real
open scoped Classical

/-- The remaining sources when a positive shift set is tried against
one prescribed set of targets. -/
noncomputable def quantitativeMisses (A P S : Finset ℕ) : Finset ℕ :=
  A.filter fun p => ∀ h ∈ S, p + h ∉ P

private theorem quantitativeMisses_insert (A P S : Finset ℕ) (h : ℕ) :
    quantitativeMisses A P (insert h S) =
      (quantitativeMisses A P S).filter (fun p => p + h ∉ P) := by
  ext p
  simp only [quantitativeMisses, mem_filter, mem_insert]
  constructor
  · rintro ⟨hp,hall⟩
    exact ⟨⟨hp,fun t ht => hall t (Or.inr ht)⟩,hall h (Or.inl rfl)⟩
  · rintro ⟨⟨hp,hall⟩,hh⟩
    exact ⟨hp,fun t ht => ht.elim (fun he => he ▸ hh) (hall t)⟩

/-- Double-count the new hits over the exact finite shift pool. -/
theorem exists_quantitative_gain (R P s : Finset ℕ) (b : ℝ) (hs : 0 < s.card)
    (hRate : ∀ p ∈ R, b ≤ partnerRate P s p) :
    ∃ h ∈ s, b * (R.card:ℝ) ≤ ((R.filter fun p => p+h ∈ P).card:ℝ) := by
  let E := partnerHits P s
  let J : Finset ↥s := univ
  have hs₀ : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hs
  have hLower : (s.card:ℝ) * (b * (R.card:ℝ)) ≤
      ∑ h ∈ J, partnerCell R E h := by
    rw [sum_partnerCell R J E (fun _ _ => subset_univ _)]
    calc
      _ = ∑ _p ∈ R, b * (s.card:ℝ) := by simp; ring
      _ ≤ _ := sum_le_sum (fun p hp => (le_div_iff₀ hs₀).mp (hRate p hp))
  by_contra! h
  have hlt (t : ↥s) : partnerCell R E t < b * (R.card:ℝ) := by
    simpa only [partnerCell, E, partnerHits, mem_filter, mem_univ, true_and] using h t.val t.property
  have hJ : J.Nonempty := ⟨⟨_,card_pos.mp hs |>.choose_spec⟩,mem_univ _⟩
  have hu := sum_lt_sum_of_nonempty hJ (fun t _ => hlt t)
  rw [sum_const, nsmul_eq_mul] at hu
  have hc : J.card = s.card := by simp [J]
  exact (not_lt_of_ge hLower) (hc ▸ hu)

/-- Any shift attaining at least the pool average contracts the surviving good sources.
This applies at every step of a greedy list chosen for maximal new coverage. -/
theorem quantitativeMisses_contract (A P S : Finset ℕ) (h : ℕ) (b : ℝ)
    (hGain : b * ((quantitativeMisses A P S).card:ℝ) ≤
      (((quantitativeMisses A P S).filter fun p => p+h ∈ P).card:ℝ)) :
    ((quantitativeMisses A P (insert h S)).card:ℝ) ≤
      (1-b)*((quantitativeMisses A P S).card:ℝ) := by
  rw [quantitativeMisses_insert]
  have hcard := card_filter_add_card_filter_not (s := quantitativeMisses A P S)
    (p := fun p => p+h ∈ P)
  have he : ((((quantitativeMisses A P S).filter fun p => p+h ∈ P).card:ℝ)) +
      (((quantitativeMisses A P S).filter fun p => p+h ∉ P).card:ℝ) =
      ((quantitativeMisses A P S).card:ℝ) := by exact_mod_cast hcard
  linarith only [he,hGain]

/-- The contraction yields a distinct set of at most k shifts.
A previously chosen shift has zero gain on the remaining sources. -/
theorem exists_quantitative_shift_set (A P s : Finset ℕ) (b : ℝ) (hs : 0 < s.card)
    (hb : b ≤ 1) (hRate : ∀ p ∈ A, b ≤ partnerRate P s p) (k : ℕ) :
    ∃ S ⊆ s, S.card ≤ k ∧
      ((quantitativeMisses A P S).card:ℝ) ≤ (1-b)^k * A.card := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp [quantitativeMisses]⟩
  | succ k ih =>
    obtain ⟨S,hSs,hSc,hS⟩ := ih
    obtain ⟨h,hhs,hgain⟩ := exists_quantitative_gain (quantitativeMisses A P S) P s b hs
      (fun p hp => hRate p (mem_filter.mp hp).1)
    refine ⟨insert h S,insert_subset hhs hSs,?_,?_⟩
    · exact (card_insert_le h S).trans (Nat.succ_le_succ hSc)
    · have hnew := quantitativeMisses_contract A P S h b hgain
      rw [pow_succ']
      exact hnew.trans (by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hb)))

/-- The quantitative finite transfer uses any set of good sources of the actual
block and any pool of admissible positive shifts. The bad-source fraction
is added only once, after the iteration. -/
theorem quantitative_inBlock_budget (X Y D b v : ℝ) (A s : Finset ℕ)
    (hA : A ⊆ primesInBlock X Y) (hs : 0 < s.card) (hP : 0 < (primesInBlock X Y).card)
    (hb : 0 < b) (hb' : b ≤ 1) (_hv : 0 ≤ v)
    (hpos : ∀ h ∈ s, 0 < h) (hD : ∀ h ∈ s, (h:ℝ) ≤ D)
    (hRate : ∀ p ∈ A, b ≤ partnerRate (primesInBlock X Y) s p)
    (hBad : (((primesInBlock X Y) \ A).card:ℝ) ≤ (primesInBlock X Y).card * (exp (-v)/2)) :
    ∃ H : Finset ℤ, AdmissibleShifts D H ∧ (∀ j ∈ H, 0 < j) ∧
      H.card ≤ ⌈(v+log 2)/b⌉₊ ∧ inBlockMissFraction X Y H ≤ exp (-v) := by
  let P := primesInBlock X Y
  let k := ⌈(v+log 2)/b⌉₊
  obtain ⟨S,hSs,hSc,hS⟩ := exists_quantitative_shift_set A P s b hs hb' hRate k
  let H := S.image (fun t : ℕ => (t:ℤ))
  have hh (j : ℤ) (hj : j ∈ H) : 0 < j ∧ (j:ℝ) ≤ D := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    exact ⟨by exact_mod_cast hpos t (hSs ht),by simpa using hD t (hSs ht)⟩
  refine ⟨H,fun j hj => ⟨(hh j hj).1.ne',?_⟩,fun j hj => (hh j hj).1,
    card_image_le.trans hSc,?_⟩
  · have hp : (0:ℝ) < (j:ℝ) := Int.cast_pos.mpr (hh j hj).1
    rw [abs_of_pos hp]
    exact (hh j hj).2
  have hsub : P \ coveredPrimesInBlock X Y H ⊆ (P \ A) ∪ quantitativeMisses A P S := by
    intro p hp
    obtain ⟨hp,hmiss⟩ := mem_sdiff.mp hp
    by_cases ha : p ∈ A
    · apply mem_union_right _ (mem_filter.mpr ⟨ha,?_⟩)
      intro j hj ht
      apply hmiss (mem_filter.mpr ⟨hp,_,mem_image_of_mem _ hj,_,ht,by push_cast; rfl⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,ha⟩)
  have hcard : ((P \ coveredPrimesInBlock X Y H).card:ℝ) ≤
      ((P \ A).card:ℝ) + (quantitativeMisses A P S).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hExp : (1-b)^k ≤ exp (-v)/2 := by
    have hceil : v+log 2 ≤ (k:ℝ)*b := (div_le_iff₀ hb).mp (Nat.le_ceil _)
    calc
      _ ≤ (exp (-b))^k := pow_le_pow_left₀ (sub_nonneg.mpr hb') (by linarith [add_one_le_exp (-b)]) _
      _ = exp (-((k:ℝ)*b)) := by rw [← exp_nat_mul]; congr 1; ring
      _ ≤ exp (-(v+log 2)) := exp_le_exp.mpr (by linarith)
      _ = _ := by rw [show -(v+log 2) = (-v)-log 2 by ring,exp_sub,exp_log (by norm_num : (0:ℝ)< 2)]
  have hpc : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP
  apply (div_le_iff₀ hpc).mpr
  have hgood : ((quantitativeMisses A P S).card:ℝ) ≤ P.card * (exp (-v)/2) := by
    refine hS.trans (le_trans (mul_le_mul hExp (Nat.cast_le.mpr (card_le_card hA))
      (Nat.cast_nonneg _) (by positivity)) ?_)
    ring_nf
    rfl
  linarith only [hcard,hBad,hgood]

private theorem exists_quantitative_gain_with_bad (P s G R : Finset ℕ)
    (hR : R ⊆ P) (b : ℝ) (hb : 0 ≤ b) (hs : 0 < s.card)
    (hRate : ∀ p ∈ G, b ≤ partnerRate P s p) :
    ∃ h ∈ s, b * ((R.card:ℝ) - ((P \ G).card:ℝ)) ≤
      ((R.filter fun p => p+h ∈ P).card:ℝ) := by
  let good := R.filter (fun p => p ∈ G)
  obtain ⟨h,hhs,hGain⟩ := exists_quantitative_gain good P s b hs
    (fun p hp => hRate p (mem_filter.mp hp).2)
  have hBadSubset : R.filter (fun p => p ∉ G) ⊆ P \ G := by
    intro p hp
    exact mem_sdiff.mpr ⟨hR (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have hPart : (good.card:ℝ) + ((R.filter (fun p => p ∉ G)).card:ℝ) = R.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := R) (p := fun p => p ∈ G)
  have hSize := (show ((R.filter (fun p => p ∉ G)).card:ℝ) ≤ ((P \ G).card:ℝ)
    from Nat.cast_le.mpr (card_le_card hBadSubset))
  have hGood : (R.card:ℝ) - ((P \ G).card:ℝ) ≤ good.card := by linarith
  have hGainSubset : good.filter (fun p => p+h ∈ P) ⊆ R.filter (fun p => p+h ∈ P) :=
    filter_subset_filter _ (filter_subset _ _)
  exact ⟨h,hhs,(mul_le_mul_of_nonneg_left hGood hb).trans
    (hGain.trans (Nat.cast_le.mpr (card_le_card hGainSubset)))⟩

/-- Every sequence choosing a shift of maximum new coverage contracts up
to the uniform bound for the bad sources. -/
theorem quantitativeMisses_of_maximal_gains (P s G : Finset ℕ) (b : ℝ)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hs : 0 < s.card)
    (hRate : ∀ p ∈ G, b ≤ partnerRate P s p) (S : ℕ → Finset ℕ)
    (hS : S 0 = ∅) (k : ℕ)
    (hStep : ∀ i < k, ∃ h, S (i+1) = insert h (S i) ∧
      ∀ j ∈ s, ((quantitativeMisses P P (S i)).filter (fun p => p+j ∈ P)).card ≤
        ((quantitativeMisses P P (S i)).filter (fun p => p+h ∈ P)).card) :
    ((quantitativeMisses P P (S k)).card:ℝ) ≤
      (1-b)^k * P.card + (P \ G).card := by
  induction k with
  | zero => simp [hS,quantitativeMisses]
  | succ k ih =>
      obtain ⟨h,he,hBest⟩ := hStep k (Nat.lt_succ_self k)
      have hPrev := ih (fun i hi => hStep i (hi.trans (Nat.lt_succ_self k)))
      let R := quantitativeMisses P P (S k)
      let B : ℝ := (P \ G).card
      obtain ⟨j,hjs,hGain⟩ := exists_quantitative_gain_with_bad P s G R
        (filter_subset _ _) b hb hs hRate
      have hSelected : b*((R.card:ℝ)-B) ≤ ((R.filter (fun p => p+h ∈ P)).card:ℝ) :=
        hGain.trans (Nat.cast_le.mpr (hBest j hjs))
      have hPart : (((R.filter (fun p => p+h ∈ P)).card:ℝ)) +
          ((R.filter (fun p => p+h ∉ P)).card:ℝ) = R.card := by
        exact_mod_cast card_filter_add_card_filter_not (s := R) (p := fun p => p+h ∈ P)
      rw [he,quantitativeMisses_insert]
      calc
        _ ≤ (1-b)*R.card+b*B := by linarith
        _ ≤ (1-b)*((1-b)^k*P.card+B)+b*B :=
          add_le_add_left (mul_le_mul_of_nonneg_left hPrev (sub_nonneg.mpr hb₁)) _
        _ = _ := by rw [pow_succ']; ring

end PrimeShifts
