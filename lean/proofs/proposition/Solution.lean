import Target

private theorem wirdaneSymmetry_involutive {n : ℕ} (τ : WirdanePattern)
    (π : Equiv.Perm (Fin n)) : wirdaneSymmetry τ (wirdaneSymmetry τ π) = π := by
  apply Equiv.ext
  intro i
  cases τ <;> simp [wirdaneSymmetry, Equiv.trans_apply]

private theorem wirdaneSymmetry_avoids_iff {n : ℕ} (τ : WirdanePattern)
    (π : Equiv.Perm (Fin n)) :
    (∀ i j l : Fin n, i < j → j < l → ¬ wirdaneOccurs .p312 (π i) (π j) (π l)) ↔
    (∀ i j l : Fin n, i < j → j < l →
      ¬ wirdaneOccurs τ (wirdaneSymmetry τ π i) (wirdaneSymmetry τ π j)
        (wirdaneSymmetry τ π l)) := by
  cases τ with
  | p312 => rfl
  | p213 =>
    constructor
    · intro avoid i j l hij hjl occurs
      apply avoid l.rev j.rev i.rev (Fin.rev_lt_rev.mpr hjl) (Fin.rev_lt_rev.mpr hij)
      simpa only [wirdaneOccurs, wirdaneSymmetry, Equiv.trans_apply, Fin.revPerm_apply]
        using occurs
    · intro avoid i j l hij hjl occurs
      apply avoid l.rev j.rev i.rev (Fin.rev_lt_rev.mpr hjl) (Fin.rev_lt_rev.mpr hij)
      simpa only [wirdaneOccurs, wirdaneSymmetry, Equiv.trans_apply, Fin.revPerm_apply,
        Fin.rev_rev] using occurs
  | p132 =>
    constructor
    · intro avoid i j l hij hjl occurs
      apply avoid i j l hij hjl
      simpa only [wirdaneOccurs, wirdaneSymmetry, Equiv.trans_apply, Fin.revPerm_apply,
        Fin.rev_lt_rev, and_comm] using occurs
    · intro avoid i j l hij hjl occurs
      apply avoid i j l hij hjl
      simpa only [wirdaneOccurs, wirdaneSymmetry, Equiv.trans_apply, Fin.revPerm_apply,
        Fin.rev_lt_rev, and_comm] using occurs
  | p231 =>
    constructor
    · intro avoid i j l hij hjl occurs
      apply avoid l.rev j.rev i.rev (Fin.rev_lt_rev.mpr hjl) (Fin.rev_lt_rev.mpr hij)
      simpa only [wirdaneOccurs, wirdaneSymmetry, Equiv.trans_apply, Fin.revPerm_apply,
        Fin.rev_lt_rev, and_comm] using occurs
    · intro avoid i j l hij hjl occurs
      apply avoid l.rev j.rev i.rev (Fin.rev_lt_rev.mpr hjl) (Fin.rev_lt_rev.mpr hij)
      simpa only [wirdaneOccurs, wirdaneSymmetry, Equiv.trans_apply, Fin.revPerm_apply,
        Fin.rev_lt_rev, Fin.rev_rev, and_comm] using occurs

private theorem wirdane_rev_distance {n : ℕ} (i : Fin n) :
    n - 1 - i.val = i.rev.val := by
  rw [Fin.val_rev]
  omega

private theorem wirdane_rev_min_iff_max {n : ℕ} (i : Fin n) :
    i.rev.val = 0 ↔ i.val + 1 = n := by
  rw [Fin.val_rev]
  have hi := i.isLt
  omega

private theorem wirdaneSymmetry_reference_iff {n k : ℕ} (τ : WirdanePattern)
    (π : Equiv.Perm (Fin n)) :
    wirdaneReferenceWithin .p312 k π ↔
      wirdaneReferenceWithin τ k (wirdaneSymmetry τ π) := by
  cases τ with
  | p312 => rfl
  | p213 =>
    simp only [wirdaneReferenceWithin, wirdaneSymmetry, Equiv.trans_apply,
      Fin.revPerm_apply, wirdane_rev_distance]
    constructor
    · intro within i hi
      exact within i.rev hi
    · intro within i hi
      simpa only [Fin.rev_rev] using within i.rev (by simpa only [Fin.rev_rev] using hi)
  | p132 =>
    simp only [wirdaneReferenceWithin, wirdaneSymmetry, Equiv.trans_apply,
      Fin.revPerm_apply, wirdane_rev_min_iff_max]
  | p231 =>
    simp only [wirdaneReferenceWithin, wirdaneSymmetry, Equiv.trans_apply,
      Fin.revPerm_apply, wirdane_rev_distance, wirdane_rev_min_iff_max]
    constructor
    · intro within i hi
      exact within i.rev hi
    · intro within i hi
      simpa only [Fin.rev_rev] using within i.rev (by simpa only [Fin.rev_rev] using hi)

private theorem wirdaneSymmetry_family_iff {n k : ℕ} (τ : WirdanePattern)
    (π : Equiv.Perm (Fin n)) :
    π ∈ wirdaneCumulativeFamily .p312 n k ↔
      wirdaneSymmetry τ π ∈ wirdaneCumulativeFamily τ n k :=
  and_congr (wirdaneSymmetry_avoids_iff τ π) (wirdaneSymmetry_reference_iff τ π)

private def wirdaneFamilyEquiv {n k : ℕ} (τ : WirdanePattern) :
    ↥(wirdaneCumulativeFamily .p312 n k) ≃ ↥(wirdaneCumulativeFamily τ n k) where
  toFun π := ⟨wirdaneSymmetry τ π.val, (wirdaneSymmetry_family_iff τ π.val).mp π.property⟩
  invFun π := ⟨wirdaneSymmetry τ π.val, (wirdaneSymmetry_family_iff τ _).mpr
    (by simpa only [wirdaneSymmetry_involutive] using π.property)⟩
  left_inv π := Subtype.ext (wirdaneSymmetry_involutive τ π.val)
  right_inv π := Subtype.ext (wirdaneSymmetry_involutive τ π.val)

private noncomputable def wirdaneCoinv {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ π ij.1 < π ij.2).card

private theorem wirdaneCoinv_eq_sub {n : ℕ} (π : Equiv.Perm (Fin n)) :
    wirdaneCoinv π = n.choose 2 - wirdaneInv π := by
  let pairs := Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2
  have pairCount : pairs.card = n.choose 2 := by
    simpa only [pairs, Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n))))
  have invFilter : (pairs.filter fun ij => π ij.2 < π ij.1).card = wirdaneInv π := by
    rw [wirdaneInv, Finset.filter_filter]
  have coinvFilter : pairs.filter (fun ij => ¬ π ij.2 < π ij.1) =
      Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ π ij.1 < π ij.2) := by
    ext ij
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    apply and_congr_right
    intro hij
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (π.injective.ne hij.ne),
      fun h => h.not_gt⟩
  have partition := Finset.card_filter_add_card_filter_not
    (s := pairs) (fun ij => π ij.2 < π ij.1)
  rw [invFilter, coinvFilter, pairCount] at partition
  rw [wirdaneCoinv]
  omega

private def wirdaneReverseIndexPair (n : ℕ) : (Fin n × Fin n) ≃ (Fin n × Fin n) where
  toFun ij := (ij.2.rev, ij.1.rev)
  invFun ij := (ij.2.rev, ij.1.rev)
  left_inv ij := by simp
  right_inv ij := by simp

private theorem wirdaneInv_reverse {n : ℕ} (π : Equiv.Perm (Fin n)) :
    wirdaneInv π = wirdaneCoinv (wirdaneSymmetry .p213 π) := by
  unfold wirdaneInv wirdaneCoinv
  apply Finset.card_equiv (wirdaneReverseIndexPair n)
  intro ij
  simp [wirdaneReverseIndexPair, wirdaneSymmetry, Equiv.trans_apply]

private theorem wirdaneInv_complement {n : ℕ} (π : Equiv.Perm (Fin n)) :
    wirdaneInv π = wirdaneCoinv (wirdaneSymmetry .p132 π) := by
  unfold wirdaneInv wirdaneCoinv
  apply Finset.card_equiv (Equiv.refl (Fin n × Fin n))
  intro ij
  simp [wirdaneSymmetry, Equiv.trans_apply]

private theorem wirdaneInv_reverse_complement {n : ℕ} (π : Equiv.Perm (Fin n)) :
    wirdaneInv π = wirdaneInv (wirdaneSymmetry .p231 π) := by
  unfold wirdaneInv
  apply Finset.card_equiv (wirdaneReverseIndexPair n)
  intro ij
  simp [wirdaneReverseIndexPair, wirdaneSymmetry, Equiv.trans_apply]

private theorem wirdaneSymmetry_statistic {n : ℕ} (τ : WirdanePattern)
    (π : Equiv.Perm (Fin n)) :
    wirdaneSelectedStatistic τ (wirdaneSymmetry τ π) = wirdaneInv π := by
  cases τ with
  | p312 => rfl
  | p213 =>
    change n.choose 2 - wirdaneInv (wirdaneSymmetry .p213 π) = wirdaneInv π
    rw [← wirdaneCoinv_eq_sub]
    exact (wirdaneInv_reverse π).symm
  | p132 =>
    change n.choose 2 - wirdaneInv (wirdaneSymmetry .p132 π) = wirdaneInv π
    rw [← wirdaneCoinv_eq_sub]
    exact (wirdaneInv_complement π).symm
  | p231 => exact (wirdaneInv_reverse_complement π).symm

theorem wishpool_solution : wishpool_target_prop := by
  intro n k _ _ τ
  exact ⟨wirdaneFamilyEquiv τ, fun π => ⟨rfl, wirdaneSymmetry_statistic τ π.val⟩⟩
