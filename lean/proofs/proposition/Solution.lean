import Target

private lemma yuAdjacent_reverse_of (l : List ℕ) (h : yuAdjacent l) : yuAdjacent l.reverse := by
  unfold yuAdjacent at h ⊢
  rw [List.isChain_reverse]
  exact h.imp (fun a b hab => by simpa [Nat.mul_comm] using hab)

private lemma not_reverse_eq_self (l : List ℕ) (hnd : l.Nodup) (hlen : 2 ≤ l.length) :
    l.reverse ≠ l := by
  intro hrev
  have h0 : 0 < l.length := by omega
  have hl : l.length - 1 < l.length := by omega
  have hne : l[0] ≠ l[l.length - 1] := by
    intro heq
    have hinj := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  have hr : l.reverse[0]'(by simpa using h0) = l[l.length - 1] := by
    simp [List.getElem_reverse]
  have hr2 : l.reverse[0]'(by simpa using h0) = l[0] := by
    simp [hrev]
  exact hne (hr2.symm.trans hr)

private lemma two_dvd_length_of_rev_inv (n : ℕ) :
    ∀ (L : List (List ℕ)), L.length ≤ n → L.Nodup →
      (∀ x ∈ L, x.reverse ∈ L) → (∀ x ∈ L, x.reverse ≠ x) → 2 ∣ L.length := by
  induction n with
  | zero =>
    intro L hle _ _ _
    have h0 : L.length = 0 := by omega
    rw [h0]
    exact ⟨0, rfl⟩
  | succ k ih =>
    intro L hle hnd hcl hne
    cases L with
    | nil => exact ⟨0, rfl⟩
    | cons a t =>
      have ha_mem : a ∈ a :: t := List.mem_cons_self
      have ha_rev_mem : a.reverse ∈ a :: t := hcl a ha_mem
      have ha_rev_ne : a.reverse ≠ a := hne a ha_mem
      have ha_rev_t : a.reverse ∈ t := by
        cases List.mem_cons.mp ha_rev_mem with
        | inl h => exact absurd h ha_rev_ne
        | inr h => exact h
      have hnd_cons := List.nodup_cons.mp hnd
      have ha_not_t : a ∉ t := hnd_cons.1
      have hnd_t : t.Nodup := hnd_cons.2
      let L' := t.erase a.reverse
      have hlen_L' : L'.length + 1 = t.length := by
        have hpos : 0 < t.length := List.length_pos_of_mem ha_rev_t
        have her : L'.length = t.length - 1 := List.length_erase_of_mem ha_rev_t
        omega
      have hlen_le : L'.length ≤ k := by
        simp only [List.length_cons] at hle
        omega
      have hnd_L' : L'.Nodup := hnd_t.erase a.reverse
      have hmem_L' : ∀ x, x ∈ L' ↔ x ∈ t ∧ x ≠ a.reverse := by
        intro x
        exact hnd_t.mem_erase_iff.trans and_comm
      have hcl_L' : ∀ x ∈ L', x.reverse ∈ L' := by
        intro x hx
        have hxt : x ∈ t := (hmem_L' x).mp hx |>.1
        have hx_ne_arev : x ≠ a.reverse := (hmem_L' x).mp hx |>.2
        have hx_ne_a : x ≠ a := fun h => ha_not_t (h ▸ hxt)
        have hrev_in : x.reverse ∈ a :: t := hcl x (List.mem_cons_of_mem a hxt)
        have hrev_ne_a : x.reverse ≠ a := by
          intro h
          apply hx_ne_arev
          rw [← h, List.reverse_reverse]
        have hrev_ne_arev : x.reverse ≠ a.reverse := by
          intro h
          apply hx_ne_a
          have h2 := congrArg List.reverse h
          simpa using h2
        have hrev_t : x.reverse ∈ t := by
          cases List.mem_cons.mp hrev_in with
          | inl h => exact absurd h hrev_ne_a
          | inr h => exact h
        exact (hmem_L' x.reverse).mpr ⟨hrev_t, hrev_ne_arev⟩
      have hne_L' : ∀ x ∈ L', x.reverse ≠ x := by
        intro x hx
        exact hne x (List.mem_cons_of_mem a ((hmem_L' x).mp hx).1)
      have hdvd : 2 ∣ L'.length := ih L' hlen_le hnd_L' hcl_L' hne_L'
      rcases hdvd with ⟨m, hm⟩
      refine ⟨m + 1, ?_⟩
      simp only [List.length_cons]
      omega

private lemma two_dvd_yuCount (n : ℕ) (hn : 2 ≤ n) : 2 ∣ yuCount n := by
  unfold yuCount
  have hnd_r : (List.range' 1 n).Nodup := List.nodup_range'
  refine two_dvd_length_of_rev_inv _ _ (le_refl _) ?_ ?_ ?_
  · exact ((List.permutations_perm_permutations' _).nodup_iff.mp (List.nodup_permutations _ hnd_r)).filter _
  · intro x hx
    rw [List.mem_filter] at hx ⊢
    rcases hx with ⟨hxp, hxa⟩
    rw [List.mem_permutations'] at hxp ⊢
    simp only [decide_eq_true_eq] at hxa ⊢
    exact ⟨(List.reverse_perm x).trans hxp, yuAdjacent_reverse_of x hxa⟩
  · intro x hx
    rw [List.mem_filter] at hx
    have hxp : x.Perm (List.range' 1 n) := List.mem_permutations'.mp hx.1
    have hnd_x : x.Nodup := hnd_r.perm hxp.symm
    have hlen_x : 2 ≤ x.length := by
      rw [hxp.length_eq, List.length_range']
      exact hn
    exact not_reverse_eq_self x hnd_x hlen_x

private lemma not_both_odd_of_prime (a b : ℕ) (hne : a ≠ b) (hp : (a * b + 1).Prime) :
    ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
  rintro ⟨ha, hb⟩
  have hmod : (a * b + 1) % 2 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, ha, hb]
  have hdvd : 2 ∣ a * b + 1 := Nat.dvd_of_mod_eq_zero hmod
  have hge : 4 ≤ a * b + 1 := by
    by_cases ha1 : a = 1
    · have hb3 : 3 ≤ b := by omega
      rw [ha1, one_mul]
      omega
    · have ha3 : 3 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      have hmul : 3 * 1 ≤ a * b := Nat.mul_le_mul ha3 hb1
      omega
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2
  · omega
  · omega

private lemma no_adj_odd (l : List ℕ) (hnd : l.Nodup) (hadj : yuAdjacent l) :
    l.IsChain (fun x y => ¬ (x % 2 = 1 ∧ y % 2 = 1)) := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a t ih =>
    cases t with
    | nil => exact List.IsChain.singleton a
    | cons b rest =>
      have hnd_ab := List.nodup_cons.mp hnd
      have hne : a ≠ b := fun h => hnd_ab.1 (h ▸ List.mem_cons_self)
      have hp : (a * b + 1).Prime := (List.isChain_cons_cons.mp hadj).1
      have hrest : yuAdjacent (b :: rest) := (List.isChain_cons_cons.mp hadj).2
      exact List.isChain_cons_cons.mpr ⟨not_both_odd_of_prime a b hne hp, ih hnd_ab.2 hrest⟩

private def countOdd (l : List ℕ) : ℕ :=
  l.countP (fun x => decide (x % 2 = 1))

private lemma countOdd_range'_odd (k : ℕ) :
    countOdd (List.range' 1 (2 * k + 1)) = k + 1 := by
  induction k with
  | zero =>
    unfold countOdd
    decide
  | succ m ih =>
    have hsplit : List.range' 1 (2 * (m + 1) + 1) =
        List.range' 1 (2 * m + 1) ++ List.range' (1 + (2 * m + 1)) 2 := by
      have h := List.range'_append (s := 1) (m := 2 * m + 1) (n := 2) (step := 1)
      simp only [one_mul] at h
      rw [h]
      simp [Nat.mul_add, Nat.add_assoc]
    rw [hsplit]
    unfold countOdd at ih ⊢
    rw [List.countP_append, ih]
    have htwo : List.range' (1 + (2 * m + 1)) 2 = [2 * m + 2, 2 * m + 3] := by
      simp [List.range'_succ]
      omega
    rw [htwo]
    have h1 : (2 * m + 2) % 2 = 0 := by omega
    have h2 : (2 * m + 3) % 2 = 1 := by omega
    simp [h1, h2]

private lemma countOdd_le_aux (m : ℕ) :
    ∀ l : List ℕ, l.length ≤ m →
      l.IsChain (fun x y => ¬ (x % 2 = 1 ∧ y % 2 = 1)) →
      2 * countOdd l ≤ l.length + 1 := by
  induction m with
  | zero =>
    intro l hle _
    cases l with
    | nil => simp [countOdd]
    | cons _ _ => simp at hle
  | succ k ih =>
    intro l hle hch
    cases l with
    | nil => simp [countOdd]
    | cons a t =>
      cases t with
      | nil =>
        unfold countOdd
        by_cases ha : a % 2 = 1 <;> simp [ha]
      | cons b rest =>
        have hch_ab := List.isChain_cons_cons.mp hch
        by_cases ha : a % 2 = 1
        · have hb : b % 2 ≠ 1 := fun hb1 => hch_ab.1 ⟨ha, hb1⟩
          have hch_rest : rest.IsChain (fun x y => ¬ (x % 2 = 1 ∧ y % 2 = 1)) := by
            cases rest with
            | nil => exact List.IsChain.nil
            | cons c r => exact (List.isChain_cons_cons.mp hch_ab.2).2
          have hle_rest : rest.length ≤ k := by
            simp only [List.length_cons] at hle
            omega
          have hih := ih rest hle_rest hch_rest
          have hco : countOdd (a :: b :: rest) = countOdd rest + 1 := by
            unfold countOdd
            simp [ha, hb]
          rw [hco]
          simp only [List.length_cons]
          omega
        · have hle_t : (b :: rest).length ≤ k := by
            simp only [List.length_cons] at hle ⊢
            omega
          have hih := ih (b :: rest) hle_t hch_ab.2
          have hco : countOdd (a :: b :: rest) = countOdd (b :: rest) := by
            unfold countOdd
            simp [ha]
          rw [hco]
          simp only [List.length_cons] at hih ⊢
          omega

private lemma alternates_of_countOdd_eq (m : ℕ) :
    ∀ l : List ℕ, l.length ≤ m →
      l.IsChain (fun x y => ¬ (x % 2 = 1 ∧ y % 2 = 1)) →
      2 * countOdd l = l.length + 1 →
      (∀ x t, l = x :: t → x % 2 = 1) ∧ l.IsChain (fun x y => x % 2 ≠ y % 2) := by
  induction m with
  | zero =>
    intro l hle _ heq
    cases l with
    | nil => simp [countOdd] at heq
    | cons _ _ => simp at hle
  | succ k ih =>
    intro l hle hch heq
    cases l with
    | nil => simp [countOdd] at heq
    | cons a t =>
      cases t with
      | nil =>
        have ha : a % 2 = 1 := by
          unfold countOdd at heq
          by_cases h1 : a % 2 = 1
          · exact h1
          · simp [h1] at heq
        refine ⟨?_, List.IsChain.singleton a⟩
        intro x t' hcons
        injection hcons with hx _
        rw [← hx]
        exact ha
      | cons b rest =>
        have hch_ab := List.isChain_cons_cons.mp hch
        have ha : a % 2 = 1 := by
          by_contra ha0
          have hle_t : (b :: rest).length ≤ k := by
            simp only [List.length_cons] at hle ⊢
            omega
          have hbound := countOdd_le_aux k (b :: rest) hle_t hch_ab.2
          have hco : countOdd (a :: b :: rest) = countOdd (b :: rest) := by
            unfold countOdd
            simp [ha0]
          rw [hco] at heq
          simp only [List.length_cons] at heq hbound
          omega
        have hb : b % 2 ≠ 1 := fun hb1 => hch_ab.1 ⟨ha, hb1⟩
        have hab_ne : a % 2 ≠ b % 2 := by omega
        have hco : countOdd (a :: b :: rest) = countOdd rest + 1 := by
          unfold countOdd
          simp [ha, hb]
        have heq_rest : 2 * countOdd rest = rest.length + 1 := by
          rw [hco] at heq
          simp only [List.length_cons] at heq
          omega
        have hch_rest : rest.IsChain (fun x y => ¬ (x % 2 = 1 ∧ y % 2 = 1)) := by
          cases rest with
          | nil => exact List.IsChain.nil
          | cons c r => exact (List.isChain_cons_cons.mp hch_ab.2).2
        have hle_rest : rest.length ≤ k := by
          simp only [List.length_cons] at hle
          omega
        have hih := ih rest hle_rest hch_rest heq_rest
        refine ⟨?_, ?_⟩
        · intro x t' hcons
          injection hcons with hx _
          rw [← hx]
          exact ha
        · apply List.isChain_cons_cons.mpr
          refine ⟨hab_ne, ?_⟩
          cases rest with
          | nil => exact List.IsChain.singleton b
          | cons c r =>
            have hc : c % 2 = 1 := hih.1 c r rfl
            have hbc_ne : b % 2 ≠ c % 2 := by omega
            exact List.isChain_cons_cons.mpr ⟨hbc_ne, hih.2⟩

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨two_dvd_yuCount, ?_⟩
  intro n l hperm hadj
  have hnd_r : (List.range' 1 n).Nodup := List.nodup_range'
  have hnd_l : l.Nodup := hnd_r.perm hperm.symm
  have hno := no_adj_odd l hnd_l hadj
  refine ⟨hno, ?_⟩
  intro hn_odd
  have hlen : l.length = n := by
    rw [hperm.length_eq, List.length_range']
  have hco_perm : countOdd l = countOdd (List.range' 1 n) := by
    unfold countOdd
    exact hperm.countP_eq _
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  have hco_eq : 2 * countOdd l = l.length + 1 := by
    rw [hco_perm, countOdd_range'_odd k, hlen]
    omega
  exact (alternates_of_countOdd_eq l.length l (le_refl _) hno hco_eq).2
