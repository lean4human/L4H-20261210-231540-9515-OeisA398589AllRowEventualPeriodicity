import Mathlib

def a398589Legal (k t x : ℕ) (h : ℕ → ℕ) : Prop :=
  k ≤ x ∧ ∀ s, s < t → h s = x → s + x < t

noncomputable def a398589RowStep (k t : ℕ) (rec : (m : ℕ) → m < t → ℕ) : ℕ := by
  classical
  exact
    if ht : t = 0 then k
    else Nat.find (show ∃ x, a398589Legal k t x
      (fun s => if hs : s < t then rec s hs else 0) from by
        classical
        let candidates : Finset ℕ := (Finset.range (t + 1)).image (fun i => k + i)
        let h : ℕ → ℕ := fun s => if hs : s < t then rec s hs else 0
        let used : Finset ℕ := (Finset.range t).image h
        have hc : candidates.card = t + 1 := by
          dsimp [candidates]
          rw [Finset.card_image_iff.mpr]
          · simp
          · intro i hi j hj hij
            exact Nat.add_left_cancel hij
        have hu : used.card ≤ t := Finset.card_image_le.trans (by simp)
        obtain ⟨x, hx, hxu⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (by omega : used.card < candidates.card)
        refine ⟨x, ?_, ?_⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          omega
        · intro s hs hsx
          exfalso
          apply hxu
          exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, hsx⟩)

noncomputable def a398589Row (k t : ℕ) : ℕ :=
  Nat.strongRec (motive := fun _ => ℕ) (a398589RowStep k) t

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, ∃ N p : ℕ, 0 < p ∧
    ∀ t : ℕ, N ≤ t → a398589Row k (t + p) = a398589Row k t
