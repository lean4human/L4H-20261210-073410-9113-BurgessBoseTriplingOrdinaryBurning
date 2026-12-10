-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Hypergraphs.BoseTriplingBurningRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  refine D5.S3.Combinatorics.Hypergraphs.BoseTriplingBurningRefutation.result ?_
  intro n H hn hnondegenerate hincrease
  with_unfolding_all
    exact h n ⟨H.complete, H.comm, H.idem, H.cancel⟩ hn hnondegenerate hincrease
