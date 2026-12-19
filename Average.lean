import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting four-point sets by deleting points

The family can be any collection of four-element subsets. In particular, the
bound of six after every deletion is an explicit hypothesis, not an assertion
about configurations of twelve points.
-/

namespace Kurz

open Finset

/-- Each member of the family survives exactly nine of the thirteen deletions. -/
theorem deletion_sum {P : Finset (ℝ × ℝ)} {F : Finset (Finset (ℝ × ℝ))}
    (hP : P.card = 13) (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P) :
    ∑ p ∈ P, (F.filter (fun A => p ∉ A)).card = F.card * 9 := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert A F hA ih =>
    obtain ⟨hsize, hsub⟩ := hF A (mem_insert_self A F)
    have hsum := ih (fun B hB => hF B (mem_insert_of_mem hB))
    have hstep (p : ℝ × ℝ) :
        ((insert A F).filter (fun B => p ∉ B)).card =
          (F.filter (fun B => p ∉ B)).card + (if p ∉ A then 1 else 0) := by
      have hnew : A ∉ F.filter (fun B => p ∉ B) := fun h => hA (mem_filter.mp h).1
      by_cases hp : p ∉ A <;> simp [filter_insert, hp, hnew]
    have hsurvive : (∑ p ∈ P, if p ∉ A then 1 else 0 : ℕ) = 9 := by
      rw [← sum_filter, ← card_eq_sum_ones, ← sdiff_eq_filter,
        card_sdiff_of_subset hsub, hP, hsize]
    simp_rw [hstep]
    rw [sum_add_distrib, hsum, hsurvive, card_insert_of_notMem hA, Nat.add_mul, Nat.one_mul]

/-- Values not attaining six contribute at most five. -/
private theorem sum_le_five_add_sixes (P : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℕ)
    (hf : ∀ p ∈ P, f p ≤ 6) :
    ∑ p ∈ P, f p ≤ P.card * 5 + (P.filter (fun p => f p = 6)).card := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have htail := ih (fun q hq => hf q (mem_insert_of_mem hq))
    have hvalue := hf p (mem_insert_self p P)
    have hnew : p ∉ P.filter (fun q => f q = 6) := fun h => hp (mem_filter.mp h).1
    rw [sum_insert hp, card_insert_of_notMem hp, filter_insert]
    by_cases h : f p = 6
    · rw [if_pos h, card_insert_of_notMem hnew]
      omega
    · rw [if_neg h]
      omega

variable {P : Finset (ℝ × ℝ)} {F : Finset (Finset (ℝ × ℝ))}

/-- The six-per-deletion bound permits at most eight members of the family. -/
theorem upperEight_of_deletions (hP : P.card = 13) (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P)
    (hdel : ∀ p ∈ P, (F.filter (fun A => p ∉ A)).card ≤ 6) : F.card ≤ 8 := by
  have h := sum_le_five_add_sixes P (fun p => (F.filter (fun A => p ∉ A)).card) hdel
  have hle := card_filter_le P (fun p => (F.filter (fun A => p ∉ A)).card = 6)
  dsimp only at h
  rw [deletion_sum hP hF] at h
  omega

/-- If there are eight members, every point lies in at least two. -/
theorem degree_ge_two_of_eight (h8 : F.card = 8)
    (hdel : ∀ p ∈ P, (F.filter (fun A => p ∉ A)).card ≤ 6) :
    ∀ p ∈ P, 2 ≤ (F.filter (fun A => p ∈ A)).card := by
  intro p hp
  have h := filter_card_add_filter_neg_card_eq_card (s := F) (fun A => p ∈ A)
  have hd := hdel p hp
  omega

/-- In the eight-member case at least seven deletions leave exactly six members. -/
theorem seven_tight_deletions_of_eight (hP : P.card = 13)
    (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P)
    (hdel : ∀ p ∈ P, (F.filter (fun A => p ∉ A)).card ≤ 6) (h8 : F.card = 8) :
    7 ≤ (P.filter (fun p => (F.filter (fun A => p ∉ A)).card = 6)).card := by
  have h := sum_le_five_add_sixes P (fun p => (F.filter (fun A => p ∉ A)).card) hdel
  dsimp only at h
  rw [deletion_sum hP hF, hP, h8] at h
  omega

/-- Equivalently, at least seven points belong to exactly two members each. -/
theorem seven_degree_two_of_eight (hP : P.card = 13)
    (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P)
    (hdel : ∀ p ∈ P, (F.filter (fun A => p ∉ A)).card ≤ 6) (h8 : F.card = 8) :
    7 ≤ (P.filter (fun p => (F.filter (fun A => p ∈ A)).card = 2)).card := by
  apply le_trans (seven_tight_deletions_of_eight hP hF hdel h8)
  apply card_le_card
  intro p hp
  obtain ⟨hmem, htight⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hmem, ?_⟩
  have h := filter_card_add_filter_neg_card_eq_card (s := F) (fun A => p ∈ A)
  omega

/-- It suffices to control the points whose deletion leaves six members. -/
theorem upperSeven_iff_tight_deletions (hP : P.card = 13)
    (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P)
    (hdel : ∀ p ∈ P, (F.filter (fun A => p ∉ A)).card ≤ 6) :
    F.card ≤ 7 ↔ ∀ p ∈ P, (F.filter (fun A => p ∉ A)).card = 6 →
      (F.filter (fun A => p ∈ A)).card ≤ 1 := by
  constructor
  · intro h7 p _ htight
    have h := filter_card_add_filter_neg_card_eq_card (s := F) (fun A => p ∈ A)
    omega
  · intro htight
    by_contra h
    have hmax := upperEight_of_deletions hP hF hdel
    have h8 : F.card = 8 := by omega
    have hcount := seven_tight_deletions_of_eight hP hF hdel h8
    obtain ⟨p, hp⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 7) hcount)
    obtain ⟨hmem, hsix⟩ := mem_filter.mp hp
    exact (by decide : ¬ (2 : ℕ) ≤ 1)
      (le_trans (degree_ge_two_of_eight h8 hdel p hmem) (htight p hmem hsix))

#print axioms deletion_sum
#print axioms upperEight_of_deletions
#print axioms degree_ge_two_of_eight
#print axioms seven_tight_deletions_of_eight
#print axioms seven_degree_two_of_eight
#print axioms upperSeven_iff_tight_deletions


/-! ## Consequences of pairwise intersections of size at most one -/

/-- Count incidences on any test set, which need not contain all members. -/
theorem degree_sum_on (S : Finset (ℝ × ℝ)) (G : Finset (Finset (ℝ × ℝ))) :
    ∑ p ∈ S, (G.filter (fun A => p ∈ A)).card = ∑ A ∈ G, (S ∩ A).card := by
  induction G using Finset.induction_on with
  | empty => simp
  | @insert A G hA ih =>
    have hstep (p : ℝ × ℝ) :
        ((insert A G).filter (fun B => p ∈ B)).card =
          (G.filter (fun B => p ∈ B)).card + (if p ∈ A then 1 else 0) := by
      have hnew : A ∉ G.filter (fun B => p ∈ B) := fun h => hA (mem_filter.mp h).1
      by_cases hp : p ∈ A <;> simp [filter_insert, hp, hnew]
    simp_rw [hstep]
    rw [sum_add_distrib, ih, ← sum_filter, ← card_eq_sum_ones, filter_mem_eq_inter,
      sum_insert hA, Nat.add_comm]

/-- Each four-point set contributes four to the sum of the degrees. -/
theorem degree_sum (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P) :
    ∑ p ∈ P, (F.filter (fun A => p ∈ A)).card = F.card * 4 := by
  rw [degree_sum_on]
  apply sum_const_nat
  intro A hA
  rw [inter_eq_right.mpr (hF A hA).2, (hF A hA).1]

theorem count_cap {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (k : ℕ) (hf : ∀ x ∈ S, f x ≤ k) : ∑ x ∈ S, f x ≤ S.card * k := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have htail := ih (fun y hy => hf y (mem_insert_of_mem hy))
    have hvalue := hf x (mem_insert_self x S)
    rw [sum_insert hx, card_insert_of_notMem hx, Nat.add_mul, Nat.one_mul]
    omega

theorem cap_saturated {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (k : ℕ) (hf : ∀ x ∈ S, f x ≤ k) (hsum : ∑ x ∈ S, f x = S.card * k) :
    ∀ x ∈ S, f x = k := by
  intro x hx
  have htail := count_cap (S.erase x) f k (fun y hy => hf y (mem_erase.mp hy).2)
  have hsplit := sum_erase_add S f hx
  have hcard : S.card = (S.erase x).card + 1 := by
    rw [card_erase_of_mem hx]
    have hpos := card_pos.mpr ⟨x, hx⟩
    omega
  rw [hcard, Nat.add_mul, Nat.one_mul] at hsum
  have hvalue := hf x hx
  omega

/-- Three other points are needed for each member through a fixed point. -/
theorem degree_le_four (hP : P.card = 13) (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P)
    (hcomp : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) :
    ∀ p ∈ P, (F.filter (fun A => p ∈ A)).card ≤ 4 := by
  intro p hp
  let G := F.filter (fun A => p ∈ A)
  let d := fun q => (G.filter (fun A => q ∈ A)).card
  have hsmall : ∀ q ∈ P.erase p, d q ≤ 1 := by
    intro q hq
    apply card_le_one.mpr
    intro A hA B hB
    obtain ⟨hAG, hqA⟩ := mem_filter.mp hA
    obtain ⟨hBG, hqB⟩ := mem_filter.mp hB
    obtain ⟨hAF, hpA⟩ := mem_filter.mp hAG
    obtain ⟨hBF, hpB⟩ := mem_filter.mp hBG
    by_contra hne
    exact (mem_erase.mp hq).1 (card_le_one.mp (hcomp A hAF B hBF hne)
      q (mem_inter.mpr ⟨hqA, hqB⟩) p (mem_inter.mpr ⟨hpA, hpB⟩))
  have htail := count_cap (P.erase p) d 1 hsmall
  rw [card_erase_of_mem hp, hP] at htail
  have hsplit := sum_erase_add P d hp
  have htotal : ∑ q ∈ P, d q = G.card * 4 :=
    degree_sum (F := G) (fun A hA => hF A (mem_filter.mp hA).1)
  have hself : d p ≤ G.card := card_filter_le G _
  change G.card ≤ 4
  omega

/-- This bound uses compatibility alone and does not assume a deletion bound. -/
theorem upperThirteen_of_compatibility (hP : P.card = 13)
    (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P)
    (hcomp : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) : F.card ≤ 13 := by
  have h := count_cap P (fun p => (F.filter (fun A => p ∈ A)).card)
    4 (degree_le_four hP hF hcomp)
  rw [degree_sum hF, hP] at h
  omega

/-- Equality in the compatibility bound forces all degrees to be four. -/
theorem degree_eq_four_of_thirteen (hP : P.card = 13)
    (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P)
    (hcomp : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) (h13 : F.card = 13) :
    ∀ p ∈ P, (F.filter (fun A => p ∈ A)).card = 4 := by
  apply cap_saturated P _ 4 (degree_le_four hP hF hcomp)
  rw [degree_sum hF, hP, h13]

/-- Along any member, the other members account for at most one incidence each. -/
theorem sum_on_member_le (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P)
    (hcomp : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (A : Finset (ℝ × ℝ)) (hA : A ∈ F) :
    ∑ p ∈ A, (F.filter (fun B => p ∈ B)).card ≤ F.card + 3 := by
  rw [degree_sum_on, ← sum_erase_add _ _ hA, inter_self, (hF A hA).1]
  have h := count_cap (F.erase A) (fun B => (A ∩ B).card) 1
    (fun B hB => hcomp A hA B (mem_erase.mp hB).2 (mem_erase.mp hB).1.symm)
  dsimp only at h
  rw [card_erase_of_mem hA] at h
  have hpos := card_pos.mpr ⟨A, hA⟩
  omega

/-- Equality also forces every distinct pair of members to meet in one point. -/
theorem inter_eq_one_of_thirteen (hP : P.card = 13)
    (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P)
    (hcomp : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) (h13 : F.card = 13) :
    ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1 := by
  intro A hA B hB hne
  have htotal : ∑ p ∈ A, (F.filter (fun C => p ∈ C)).card = A.card * 4 :=
    sum_const_nat (fun p hp => degree_eq_four_of_thirteen hP hF hcomp h13 p ((hF A hA).2 hp))
  rw [degree_sum_on, ← sum_erase_add _ _ hA, inter_self, (hF A hA).1] at htotal
  apply cap_saturated (F.erase A) (fun C => (A ∩ C).card) 1
    (fun C hC => hcomp A hA C (mem_erase.mp hC).2 (mem_erase.mp hC).1.symm)
    _ B (mem_erase.mpr ⟨hne.symm, hB⟩)
  dsimp only
  rw [card_erase_of_mem hA, h13]
  omega

#print axioms degree_sum_on
#print axioms degree_sum
#print axioms degree_le_four
#print axioms upperThirteen_of_compatibility
#print axioms degree_eq_four_of_thirteen
#print axioms sum_on_member_le
#print axioms inter_eq_one_of_thirteen

private theorem weighted_incidence (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P)
    (w : ℝ × ℝ → ℕ) :
    ∑ p ∈ P, (F.filter (fun A => p ∈ A)).card * w p =
      ∑ A ∈ F, ∑ p ∈ A, w p := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert A F hA ih =>
    have hsub := (hF A (mem_insert_self A F)).2
    have htail := ih (fun B hB => hF B (mem_insert_of_mem hB))
    have hstep (p : ℝ × ℝ) :
        ((insert A F).filter (fun B => p ∈ B)).card * w p =
          (F.filter (fun B => p ∈ B)).card * w p + (if p ∈ A then w p else 0) := by
      have hnew : A ∉ F.filter (fun B => p ∈ B) := fun h => hA (mem_filter.mp h).1
      by_cases hp : p ∈ A <;> simp [filter_insert, hp, hnew, Nat.add_mul]
    simp_rw [hstep]
    rw [sum_add_distrib, htail, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub,
      sum_insert hA, Nat.add_comm]

/-- Counting ordered pairs of distinct members with a marked common point.
Under compatibility every intersecting pair has precisely one possible mark. -/
theorem ordered_intersection_sum (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P) :
    ∑ p ∈ P, (F.filter (fun A => p ∈ A)).card * ((F.filter (fun A => p ∈ A)).card - 1) =
      ∑ A ∈ F, ∑ B ∈ F.erase A, (A ∩ B).card := by
  rw [weighted_incidence hF (fun p => (F.filter (fun A => p ∈ A)).card - 1)]
  apply sum_congr rfl
  intro A hA
  have haux :
      (∑ p ∈ A, ((F.filter (fun B => p ∈ B)).card - 1)) + A.card =
        ∑ p ∈ A, (F.filter (fun B => p ∈ B)).card := by
    rw [card_eq_sum_ones A, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have hpos : 0 < (F.filter (fun B => p ∈ B)).card :=
      card_pos.mpr ⟨A, mem_filter.mpr ⟨hA, hp⟩⟩
    omega
  rw [degree_sum_on, ← sum_erase_add _ _ hA, inter_self] at haux
  exact Nat.add_right_cancel haux

/-- At most one shared point for each ordered pair of distinct members. -/
theorem ordered_intersection_bound (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P)
    (hcomp : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) :
    ∑ p ∈ P, (F.filter (fun A => p ∈ A)).card * ((F.filter (fun A => p ∈ A)).card - 1) ≤
      F.card * (F.card - 1) := by
  rw [ordered_intersection_sum hF]
  apply count_cap
  intro A hA
  have h := count_cap (F.erase A) (fun B => (A ∩ B).card) 1
    (fun B hB => hcomp A hA B (mem_erase.mp hB).2 (mem_erase.mp hB).1.symm)
  rw [card_erase_of_mem hA, Nat.mul_one] at h
  exact h

#print axioms ordered_intersection_sum
#print axioms ordered_intersection_bound

private theorem degree_square_ineq (S : Finset (ℝ × ℝ)) (d : ℝ × ℝ → ℕ) :
    (∑ p ∈ S, d p) * 5 ≤ (∑ p ∈ S, d p * d p) + S.card * 6 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hsingle : d p * 5 ≤ d p * d p + 6 := by
      by_cases h : 5 ≤ d p
      · exact le_trans (Nat.mul_le_mul_left (d p) h) (Nat.le_add_right _ _)
      · have hc : d p = 0 ∨ d p = 1 ∨ d p = 2 ∨ d p = 3 ∨ d p = 4 := by omega
        rcases hc with h0 | h1 | h2 | h3 | h4 <;> simp_all
    rw [sum_insert hp, sum_insert hp, card_insert_of_notMem hp]
    omega

/-- Eight members on thirteen points determine at least 25 unordered
intersections, counted with multiplicity. This needs no deletion hypothesis. -/
theorem ordered_intersection_lower_of_eight (hP : P.card = 13)
    (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P) (h8 : F.card = 8) :
    50 ≤ ∑ A ∈ F, ∑ B ∈ F.erase A, (A ∩ B).card := by
  have h := degree_square_ineq P (fun p => (F.filter (fun A => p ∈ A)).card)
  rw [degree_sum hF, hP, h8,
    weighted_incidence hF (fun p => (F.filter (fun A => p ∈ A)).card)] at h
  have hx : (∑ A ∈ F, ∑ p ∈ A, (F.filter (fun B => p ∈ B)).card) =
      (∑ A ∈ F, ∑ B ∈ F.erase A, (A ∩ B).card) + F.card * 4 := by
    have hconstant : (∑ _A ∈ F, (4 : ℕ)) = F.card * 4 := sum_const_nat (fun _ _ => rfl)
    rw [← hconstant, ← sum_add_distrib]
    apply sum_congr rfl
    intro A hA
    rw [degree_sum_on, ← sum_erase_add _ _ hA, inter_self, (hF A hA).1]
  rw [hx, h8] at h
  omega

/-- Each designated member has a distinct companion meeting every other
member. In particular there are at least two such universal members. -/
theorem universal_away_of_eight (hP : P.card = 13)
    (hF : ∀ A ∈ F, A.card = 4 ∧ A ⊆ P)
    (hcomp : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) (h8 : F.card = 8)
    (X : Finset (ℝ × ℝ)) (hX : X ∈ F) :
    ∃ A ∈ F, A ≠ X ∧ ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1 := by
  let f := fun A => ∑ B ∈ F.erase A, (A ∩ B).card
  have hub : ∀ A ∈ F, f A ≤ 7 := by
    intro A hA
    have h := count_cap (F.erase A) (fun B => (A ∩ B).card) 1
      (fun B hB => hcomp A hA B (mem_erase.mp hB).2 (mem_erase.mp hB).1.symm)
    rw [card_erase_of_mem hA, h8] at h
    exact h
  have hgood : ∃ A ∈ F.erase X, f A = 7 := by
    by_contra hbad
    have hsmall : ∀ A ∈ F.erase X, f A ≤ 6 := by
      intro A hA
      have hn : f A ≠ 7 := fun h => hbad ⟨A, hA, h⟩
      have hle := hub A (mem_erase.mp hA).2
      omega
    have htail := count_cap (F.erase X) f 6 hsmall
    rw [card_erase_of_mem hX, h8] at htail
    have hsplit := sum_erase_add F f hX
    have htotal : 50 ≤ ∑ A ∈ F, f A := ordered_intersection_lower_of_eight hP hF h8
    have hfirst := hub X hX
    omega
  obtain ⟨A, hAway, heq⟩ := hgood
  obtain ⟨hne, hA⟩ := mem_erase.mp hAway
  refine ⟨A, hA, hne, ?_⟩
  intro B hB hAB
  apply cap_saturated (F.erase A) (fun C => (A ∩ C).card) 1
    (fun C hC => hcomp A hA C (mem_erase.mp hC).2 (mem_erase.mp hC).1.symm)
    _ B (mem_erase.mpr ⟨hAB.symm, hB⟩)
  rw [card_erase_of_mem hA, h8]
  exact heq

#print axioms ordered_intersection_lower_of_eight
#print axioms universal_away_of_eight

end Kurz
