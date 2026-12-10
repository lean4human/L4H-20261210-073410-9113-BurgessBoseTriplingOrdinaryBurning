import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-- Pair completion of a Steiner triple system, with the diagonal extended idempotently. -/
structure BoseBurningSteinerSystem (α : Type) where
  complete : α → α → α
  comm : ∀ x y, complete x y = complete y x
  idem : ∀ x, complete x x = x
  cancel : ∀ x y, complete x (complete x y) = y

variable {α : Type} [LinearOrder α]

def boseBurningPairs (s : Finset α) : Finset (α × α) :=
  (s.product s).filter fun p => p.1 < p.2

/-- Simultaneously add the completions of all pairs in the preceding burned set. -/
def boseBurningSpread (H : BoseBurningSteinerSystem α) (s : Finset α) : Finset α :=
  s ∪ (boseBurningPairs s).image fun p => H.complete p.1 p.2

/-- A round propagates from the preceding burned set and adds its chosen source. -/
def boseBurningStep (H : BoseBurningSteinerSystem α) (s : Finset α) (u : α) : Finset α :=
  insert u (boseBurningSpread H s)

/-- Burned set after the given sources, starting from an arbitrary initial set. -/
def boseBurningFold (H : BoseBurningSteinerSystem α) (s : Finset α) (sources : List α) : Finset α :=
  sources.foldl (boseBurningStep H) s

/-- A legal source can be reached by same-round propagation, but cannot already be burned. -/
def boseBurningLegal (H : BoseBurningSteinerSystem α) (s : Finset α) : List α → Bool
  | [] => true
  | u :: rest => decide (u ∉ s) && boseBurningLegal H (boseBurningStep H s u) rest

/-- A complete ordinary burning run from the empty set. -/
def BoseBurningRun [Fintype α] (H : BoseBurningSteinerSystem α) (sources : List α) : Prop :=
  boseBurningLegal H ∅ sources = true ∧ boseBurningFold H ∅ sources = Finset.univ

private def boseBurningTiltedLayer (i j : Fin 3) : Fin 3 :=
  if i = j then i + 1 else if j = i + 1 then i else j

private def boseBurningVerticalLayer (i j : Fin 3) : Fin 3 := 0 - i - j

private theorem boseBurningTiltedComm : ∀ i j, boseBurningTiltedLayer i j = boseBurningTiltedLayer j i := by decide
private theorem boseBurningTiltedCancel : ∀ i j, boseBurningTiltedLayer i (boseBurningTiltedLayer i j) = j := by decide
private theorem boseBurningVerticalComm : ∀ i j, boseBurningVerticalLayer i j = boseBurningVerticalLayer j i := by decide
private theorem boseBurningVerticalIdem : ∀ i, boseBurningVerticalLayer i i = i := by decide
private theorem boseBurningVerticalCancel : ∀ i j, boseBurningVerticalLayer i (boseBurningVerticalLayer i j) = j := by decide

omit [LinearOrder α] in
private theorem boseBurningCompleteNeLeft (H : BoseBurningSteinerSystem α) {x y : α} (h : x ≠ y) :
    H.complete x y ≠ x := by
  intro e
  apply h
  calc
    x = H.complete x x := (H.idem x).symm
    _ = H.complete x (H.complete x y) := congrArg (H.complete x) e.symm
    _ = y := H.cancel x y

private def boseBurningTripledComplete (H : BoseBurningSteinerSystem α) (x y : α × Fin 3) : α × Fin 3 :=
  if x.1 = y.1 then (x.1, boseBurningVerticalLayer x.2 y.2)
  else (H.complete x.1 y.1, boseBurningTiltedLayer x.2 y.2)

/-- Bose tripling has the vertical triples and the triples
`{(x,i), (y,i), (H.complete x y,i+1)}` with `x ≠ y`. -/
private def boseBurningTripledOnProduct (H : BoseBurningSteinerSystem α) : BoseBurningSteinerSystem (α × Fin 3) where
  complete := boseBurningTripledComplete H
  comm x y := by
    by_cases h : x.1 = y.1
    · simp [boseBurningTripledComplete, h, boseBurningVerticalComm]
    · simp [boseBurningTripledComplete, h, Ne.symm h, H.comm x.1 y.1, boseBurningTiltedComm]
  idem x := by simp [boseBurningTripledComplete, boseBurningVerticalIdem]
  cancel x y := by
    by_cases h : x.1 = y.1
    · simp [boseBurningTripledComplete, h, boseBurningVerticalCancel]
    · simp [boseBurningTripledComplete, h, Ne.symm (boseBurningCompleteNeLeft H h), H.cancel, boseBurningTiltedCancel]

/-- Encode Bose points by `(x,i) ↦ 3*x+i`. -/
def boseBurningTripled {n : ℕ} (H : BoseBurningSteinerSystem (Fin n)) : BoseBurningSteinerSystem (Fin (n * 3)) where
  complete x y :=
    finProdFinEquiv ((boseBurningTripledOnProduct H).complete (finProdFinEquiv.symm x) (finProdFinEquiv.symm y))
  comm x y := by rw [(boseBurningTripledOnProduct H).comm]
  idem x := by simp only [(boseBurningTripledOnProduct H).idem, Equiv.apply_symm_apply]
  cancel x y := by
    simp only [Equiv.symm_apply_apply, (boseBurningTripledOnProduct H).cancel, Equiv.apply_symm_apply]

/-- A subsystem is a set closed under pair completion. -/
def BoseBurningClosed (H : BoseBurningSteinerSystem α) (s : Finset α) : Prop :=
  ∀ ⦃x y⦄, x ∈ s → y ∈ s → H.complete x y ∈ s

private theorem boseBurningSubsetStep (H : BoseBurningSteinerSystem α) (s : Finset α) (a : α) : s ⊆ boseBurningStep H s a :=
  fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)

private theorem boseBurningExistsLegalCompletion [Fintype α] (H : BoseBurningSteinerSystem α) (s : Finset α) :
    ∃ xs, boseBurningLegal H s xs = true ∧ boseBurningFold H s xs = Finset.univ := by
  by_cases h : s = Finset.univ
  · exact ⟨[], rfl, h⟩
  · have hs : s ⊂ Finset.univ := lt_of_le_of_ne (Finset.subset_univ _) h
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card (Finset.card_lt_card hs)
    have hg : s ⊂ boseBurningStep H s a :=
      lt_of_le_of_ne (boseBurningSubsetStep H s a) fun e =>
        ha (e.symm ▸ Finset.mem_insert_self a (boseBurningSpread H s))
    obtain ⟨xs, hxs, hdone⟩ := boseBurningExistsLegalCompletion H (boseBurningStep H s a)
    exact ⟨a :: xs, by simp [boseBurningLegal, ha, hxs], hdone⟩
termination_by (Finset.univ : Finset α).card - s.card
decreasing_by
  have h₁ := Finset.card_lt_card hg
  have h₂ := Finset.card_le_card (Finset.subset_univ (boseBurningStep H s a))
  omega

theorem boseBurningExistsRunLength [Fintype α] (H : BoseBurningSteinerSystem α) :
    ∃ k, ∃ xs : List α, BoseBurningRun H xs ∧ xs.length = k := by
  obtain ⟨xs, hxs, hdone⟩ := boseBurningExistsLegalCompletion H ∅
  exact ⟨xs.length, xs, ⟨hxs, hdone⟩, rfl⟩

/-- The least length of a complete legal ordinary burning run. -/
noncomputable def boseBurningNumber [Fintype α] (H : BoseBurningSteinerSystem α) : ℕ := by
  classical
  exact Nat.find (boseBurningExistsRunLength H)

/-- The least closed superset of the seed contains the target. -/
def BoseBurningGenerates (H : BoseBurningSteinerSystem α) (seed target : Finset α) : Prop :=
  ∀ s, BoseBurningClosed H s → seed ⊆ s → target ⊆ s

omit [LinearOrder α] in
private theorem boseBurningExistsSeedSize (H : BoseBurningSteinerSystem α) (target : Finset α) :
    ∃ k, ∃ seed ⊆ target, BoseBurningGenerates H seed target ∧ seed.card = k :=
  ⟨target.card, target, fun _ h => h, fun _ _ h => h, rfl⟩

/-- The smallest seed inside the subsystem whose closure contains the subsystem. -/
noncomputable def boseBurningLazyNumber (H : BoseBurningSteinerSystem α) (target : Finset α) : ℕ := by
  classical
  exact Nat.find (boseBurningExistsSeedSize H target)

/-- All inclusion-maximal nonempty proper subsystems have lazy burning number one less. -/
def BoseBurningNondegenerate [Fintype α] (H : BoseBurningSteinerSystem α) : Prop :=
  ∀ K : Finset α, K.Nonempty → K ≠ Finset.univ → BoseBurningClosed H K →
    (∀ L : Finset α, K ⊂ L → BoseBurningClosed H L → L = Finset.univ) →
    boseBurningLazyNumber H K = boseBurningLazyNumber H Finset.univ - 1

/-- Isomorphism to the nonzero binary vectors, with distinct-pair completion by addition. -/
def BoseBurningProjective (H : BoseBurningSteinerSystem α) : Prop :=
  ∃ d : ℕ, ∃ e : α ≃ {v : Fin (d + 1) → Fin 2 // v ≠ fun _ => 0},
    ∀ x y, x ≠ y → ∀ i, (e (H.complete x y)).val i = (e x).val i + (e y).val i

/-- Isomorphism to the ternary affine space, with completion given by the third point on a line. -/
def BoseBurningAffine (H : BoseBurningSteinerSystem α) : Prop :=
  ∃ d : ℕ, ∃ e : α ≃ (Fin d → Fin 3),
    ∀ x y i, e (H.complete x y) i = 0 - e x i - e y i

/-- The ordinary-burning implication for the Bose construction in §5 of arXiv:2608.25627v1. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (H : BoseBurningSteinerSystem (Fin n)), 0 < n → BoseBurningNondegenerate H →
    boseBurningNumber H < boseBurningNumber (boseBurningTripled H) →
      BoseBurningProjective H ∨ BoseBurningAffine H
