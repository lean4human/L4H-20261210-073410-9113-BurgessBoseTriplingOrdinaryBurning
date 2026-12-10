-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Hypergraphs.BoseTriplingBurningRefutation

open D5.S3.Combinatorics.Hypergraphs.BoseTriplingBurningRefutation

private theorem boseBurningNumber_eq_upstream {α : Type} [LinearOrder α] [Fintype α]
    (H : Steiner α) (T : BoseBurningSteinerSystem α) (hc : T.complete = H.complete) :
    boseBurningNumber T = burning H := by
  classical
  have hstep : boseBurningStep T = step H := by
    funext s u
    unfold boseBurningStep step boseBurningSpread spread boseBurningPairs pairs
    rw [hc]
  have hlegal (s : Finset α) (xs : List α) :
      boseBurningLegal T s xs = legal H s xs := by
    induction xs generalizing s with
    | nil => rfl
    | cons u xs ih =>
      simp only [boseBurningLegal, legal, hstep, ih]
  have hrun (xs : List α) : BoseBurningRun T xs ↔ Run H xs := by
    simp only [BoseBurningRun, Run, hlegal, boseBurningFold, burned, hstep]
  unfold boseBurningNumber burning
  apply le_antisymm
  · obtain ⟨xs, hr, hl⟩ := Nat.find_spec (exists_run_length H)
    exact Nat.find_min' (boseBurningExistsRunLength T) ⟨xs, (hrun xs).mpr hr, hl⟩
  · obtain ⟨xs, hr, hl⟩ := Nat.find_spec (boseBurningExistsRunLength T)
    exact Nat.find_min' (exists_run_length H) ⟨xs, (hrun xs).mp hr, hl⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  refine D5.S3.Combinatorics.Hypergraphs.BoseTriplingBurningRefutation.result ?_
  intro n H hn hnondegenerate hincrease
  let T : BoseBurningSteinerSystem (Fin n) := ⟨H.complete, H.comm, H.idem, H.cancel⟩
  have hc : T.complete = H.complete := rfl
  have hct : (boseBurningTripled T).complete = (bose H).complete := by
    with_unfolding_all rfl
  have hi : boseBurningNumber T < boseBurningNumber (boseBurningTripled T) := by
    rw [boseBurningNumber_eq_upstream H T hc,
      boseBurningNumber_eq_upstream (bose H) (boseBurningTripled T) hct]
    exact hincrease
  with_unfolding_all
    exact h n T hn hnondegenerate hi
